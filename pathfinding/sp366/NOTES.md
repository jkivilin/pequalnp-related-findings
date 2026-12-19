# Project 366 notes: the depth thresholds above 365

Labels: [cited X] = read today in the paper text under papers/ (file and line given);
[cited-2] = read only as a statement about another paper; [Lean] = compiled today or in 363-365;
[by hand] = my argument, not checked by anyone else; [computed] = tools/check_depth.py, floats;
[mem] = from memory, not read. "Our system" = the Section 2.2 rules of Xiao arXiv 2612.22450 as
formalized in SP363 (Final.lean 6802-7025). N = 3qb(b-1)/2 is the number of variables of the
Tseitin CNF mod q on G_b.

## 1. Quotes (step 1)

Q-FPS. Filmus, Pitassi, Santhanam, "Exponential lower bounds for AC0-Frege imply superpolynomial
Frege lower bounds", ACM ToCT (journal version from the first author's page; papers/fps.txt).
- Lines 75-80 (introduction): "We show that progress on the first question would lead to
  progress on the second, by giving a general simulation of polynomial-size Frege proofs by
  subexponential-size bounded-depth Frege proofs. More precisely, we show that even a
  2^(n^(omega(1/d))) proof size lower bound for proving CNF tautologies in depth d Frege would
  translate to a superpolynomial proof size lower bound for Frege."
- Lines 243-246: "THEOREM 3.1. Let phi be a formula provable in Frege in size s, satisfying
  ldp(phi) <= C log s. For every k >= 1 there is an AC0_{k+4}-Frege proof of phi of size
  2^(O(k s^(O(C/k))))."
- Lines 247-251: "COROLLARY 3.2. Let phi be a formula of size s and logical depth at most
  C log s, and let c be an integer. If phi has a Frege proof of size O(s^l) then for every k >= 1
  there is an AC0_{k+4}-Frege proof of phi of size 2^(O(k s^(O(lC/k))))."
- Lines 252-255: "We comment that sometimes depth is defined without counting negations, and in
  that case the proofs constructed in Theorem 3.1 have depth k + 3 rather than k + 4."
- System (lines 151-206): sequent calculus PK over binary and, or, not; depth of a formula =
  number of runs of equal connectives on a root-to-leaf path, maximized; "A cut-depth k proof,
  also called an AC0_k-Frege proof, is a PK proof in which every cut formula in the proof has
  depth at most k"; equivalent to the all-formulas definition "if the proven formula has depth
  at most k". Size = "the sum of the sizes of all formulas occurring in the proof".
- Lines 284-292, on CNFs: "It is a well-known open problem to improve the lower bound to
  exp(n^(1/d)) for the pigeonhole principle, or for any other CNF formula." (2013; for Tseitin
  and AC0-Frege this is what Q-GIRS below settled later.)
The O() constants in Theorem 3.1 are not given in the statement.

Q-GIRS. Galesi, Itsykson, Riazanov, Sofronova, "Bounded-depth Frege complexity of Tseitin
formulas for all graphs", ECCC TR19-069 (version of 6 May 2019; papers/girs.txt). Tseitin mod 2
only, one variable per edge.
- Lines 98-101: "Theorem 1. There is a constant K such that for any graph G over n nodes and for
  all d <= K log n / log log n, every depth-d Frege proof of T(G, f) has size at least
  2^(tw(G)^(Omega(1/d))). Furthermore, for all large enough d there exist depth-d Frege proofs of
  T(G, f) of size 2^(tw(G)^(O(1/d))) poly(|T(G, f)|)."
- Lines 497-500: "Theorem 19. Let G(V, E) be a connected undirected graph and T(G, f) be an
  unsatisfiable Tseitin formula. Then for all large enough d the formula T(G, f) has a
  derivation of depth d and size 2^(tw(G)^(O(1/d))) poly(|T(G, f)|)."
- System (lines 152-200): formulas over binary or, and, unary not, constants; "The depth of a
  formula is the maximal number of alternations of types of connectives over all the paths from
  the root to a leaf plus one"; proofs as Pudlak-Buss games; Lemma 3 converts to and from Frege
  derivations with depth d + O(1) and polynomial size.
- Line 113-114: consequence (1) "polynomial size Frege proofs of T(G, f) of depth log(tw(G))".
- The lower bound goes through a wall of side Omega(t^(1/37)) (lines 472-492), so the constant
  in Omega(1/d) is small and not stated.

Q-BGIP. Buss, Grigoriev, Impagliazzo, Pitassi, "Linear gaps between degrees for the polynomial
calculus modulo distinct primes", journal version from the first author's page (papers/bgip.txt).
Roles of p and q are swapped relative to ours: their Tseitin is mod p, their field has
characteristic q.
- Lines 706-708: "Theorem 15. Let F be a field of characteristic q containing a primitive p-th
  root of unity, and let G_n be an r-regular graph with expansion eps. Then, for all
  d < eps n/8, there is no degree d PC refutation of TS_n(p) over F."
- Lines 781-783: "Corollary 21. Let q >= 2 be a prime such that q does not divide p and let F be
  a field of characteristic q. Any PC-refutation of the BTS_{n,p} polynomials requires degree
  > delta n, for some constant delta > 0." BTS is the Boolean version (lines 239-249): indicator
  variables x_{e,i} per directed edge and residue, each edge one charge, reversed edge negated,
  vertex sums 1 mod p.
- Lines 84-90: "[12] show that a linear degree lower bound implies an exponential size lower
  bound. In fact, the latter result is also true for size in the PCR system which can simulate
  both resolution and polynomial calculus refutations ([1]). So our results also imply the
  (known) lower bounds for resolution proofs of the Tseitin tautologies ([18])."
- Lines 797-804: "any polynomial calculus refutation of a constant degree system of polynomials
  requires size 2^(Omega(d^2/n)), where d is the minimal degree of such a refutation, and n is
  the number of variables ... Hence, any proof requires size 2^(Omega(n))".
This settles the depth-1 citation left open in the 365 review: for mod 3 Tseitin in an indicator
encoding on constant-degree expanders, resolution size is 2^(Omega(n)) [cited BGIP: Cor. 21 with
the size-degree relation and the PCR simulation, as the paper itself says]. Their encoding has
variables for both directions of an edge; ours has one direction with a sign. [by hand]
Substituting x_{(j,i),a} := x_{(i,j),-a} turns their clauses into ours or into tautologies, so a
resolution refutation of ours of size S gives one of theirs of size <= S; the bound transfers to
our encoding in the direction needed.

Q-LNSS [cited-2]. Lagarde, Nordstrom, Sokolov, Swernofsky, ITCS 2020 (papers/lnss.txt, lines
75-80): Impagliazzo et al. "showed a strong connection between these two measures: if a k-CNF
formula over n variables admits a PCR refutation of size S then there is also a refutation of
degree k + O(sqrt(n log S)). This result, which is known by [21] to be tight" ([21] =
Galesi-Lauria, Optimality of size-degree trade-offs for polynomial calculus). Galesi-Lauria
itself was not obtained. [mem] The witnessing family is the graph ordering principle, which has
polynomial-size resolution refutations (Stalmarck; Bonet-Galesi).

Not found as papers today: Hastad (grids), Pitassi-Rossman-Servedio-Tan; they are quoted inside
Q-GIRS (its Theorem 17 and introduction) and nothing below depends on them directly.

## 2. The threshold, with directions (Q1)
T1 [cited FPS Thm 3.1]. Frege proof of size s of a balanced formula  ==>  AC0_{k+4}-Frege proof
of size 2^(A k s^(B C/k)), A and B the unstated constants.
Contrapositive: if every AC0_{k+4}-Frege proof of phi is larger than 2^(A k s^(B C/k)) for some
k, then phi has no Frege proof of size s.
Consequence stated by the authors: a depth-d lower bound 2^(n^(omega(1/d))) for CNFs  ==>
superpolynomial Frege lower bounds. Never the converse: Frege lower bounds are not known to
follow from anything weaker, and a depth-d proof is already a Frege proof.
T2 [by hand from Cor. 3.2]. A lower bound of the exact shape exp(s^(c/d)) at every depth d, for
a CNF family of size s, gives only: no Frege proof of size O(s^l) for l < c/(B C). That is a
fixed-polynomial Frege bound, and it says something only if c > B C >= B (a minimally
unsatisfiable CNF needs proof size >= s anyway). B is not stated in the paper.
T3 [by hand + Lean, section 4]. Our system contains AC0-Frege with one extra level of depth, so
T1 and T2 apply to lower bounds proved for our system: a size lower bound for our system at
depth k + 4 is, up to a polynomial, a size lower bound for the FPS proofs of Theorem 3.1 (depth
k + 3 when negations are not counted, as in our depth measure).

## 3. Where 365 stands (Q2) [computed + by hand]
365: floor(b^(7/80)/(2*10^11)) < 100(p+1)((p-1) ceil(4 ln(4S+4)))^d. In terms of N:
ln S >= N^(c/d)/const_d with c = 7/160 = 0.04375. The exponent decays exactly like 1/d: the
threshold shape omega(1/d) is not met, and T2 gives l < 0.04375/(B C), nothing.
Depth range where the inequality excludes polynomial size (tools/check_depth.py, ALL OK):
largest d at which S = N^k is excluded, q = 3, p = 2:

  log10 b |  k=1 |  k=2 | k=10 | k=100 | ln N / ln ln N
  160     |    0 |    0 |    0 |     0 | 112
  241     |    2 |    1 |    1 |     1 | 158
  300     |    3 |    3 |    2 |     2 | 191
  1000    |   17 |   16 |   14 |    11 | 546
  10^4    |  163 |  154 |  137 |   118 | 4289
  10^6    | 12041| 11562| 10584|  9442 | 300154

(q = 2, p = 3 is slightly smaller: 1 at 241, 16 at 1000, 11562 at 10^6 for k = 1.) The range is d <= about 0.04 ln N / ln ln N, which is the
paper's own "d = Omega(log N / log log N)" with the constant made explicit. Frege lines are
balanced formulas of depth about log2 s >= 1.44 ln N: a factor about 36 ln ln N above the range.
For S = exp(N^eps) the excluded depths are d <= about 0.044/eps for large b (43 at eps = 0.001,
4 at 0.01, 1 at 0.04).

## 4. Our system contains bounded-depth Frege (step 3) [Lean + by hand]
lean/Derived.lean (351 lines; lines 26-255 are Final.lean 6796-7025 verbatim, cmp identical;
exit 0; standard axioms; logs/Derived.log) proves three derived rules, each as an explicit list
of appended lines:
- dnI: from OR(Gamma, A) derive OR(Gamma, not not A): 2 lines.
- dnE: from OR(Gamma, not not A) derive OR(A, Gamma): 2 lines.
- negDisjI: from OR(Gamma, not OR(as)) and OR(Gamma, not OR(bs)) derive
  OR(Gamma, not OR(as ++ bs)): 6 lines (excluded middle, merge, unmerge, cut, unmerge, cut).
[by hand] With the primitive rules (excluded middle, both weakenings, cut on any formula, merge
and unmerge on whole lines) this is a one-sided sequent calculus over unbounded OR and NOT:
a sequent Gamma -> Delta becomes the line OR(not Gamma, Delta); and := not OR not, written flat
(one disj node per maximal run of equal binary connectives). Then
  axiom A -> A = excluded middle; weakening, contraction, permutation = weak2 and the set
  reading; cut = cut; not-left, not-right = identity or dnI/dnE; or-right, and-left = unmerge
  (and dnI); or-left, and-right = negDisjI.
Each PK inference costs at most 6 lines, each no longer than the conclusion plus the formula
introduced, so size grows by a constant factor per rule (quadratic at worst when counted as
total tree size over rewritten lines). Depth: a formula with r runs becomes a tree with r
nested disj nodes; the line adds one. The six lines of negDisjI nest OR(as) or OR(bs) once
inside the line, never deeper than D = OR(as ++ bs) itself (depth_mem_le, depth_disj_le [Lean]
are the two facts used). So: PK proof with all formulas of depth <= k (runs of and/or, negations
not counted)  ==>  refutation in our system of depth <= k + 1, polynomial size. With Q-FPS:
Frege size s  ==>  our system at depth k + 4, size 2^(O(k s^(O(C/k)))) up to a polynomial.
Not formalized: the translation as a whole (only the three derived rules are Lean), and the
conversion between "proof of a tautology" and "refutation of a CNF" (standard: start from the
initial clauses as the antecedent).
The other direction (our system without MOD gates into PK at depth + O(1)) I did not check.

## 5. Tseitin cannot cross the threshold (Q3)
G_b: [by hand] contracting each path gives K_b, so tw(G_b) >= b - 1. Order the vertices so that
(i,j) and (j,i) are adjacent and the pairs {i,j}, i <= j, run lexicographically: a path edge
(i,j)-(i,j+1) with i < j joins consecutive pairs, and with i > j joins pair (j,i) to pair
(j+1,i); any cut is crossed by at most about 2b edges. So cutwidth, pathwidth and treewidth are
O(b): tw(G_b) = Theta(b).
q = 2 [cited GIRS Thm 19 + section 4 + by hand]: T(G_b, f) has depth-d Frege derivations of size
2^(b^(O(1/d))) poly(b) for all large enough d. Our q = 2 CNF has two indicator variables per
edge; each clause of T(G_b, f) in y_e := x_{e,1} follows from our clauses by at most 3
resolution steps (resolve not x_{e,0} against the edge clause x_{e,0} or x_{e,1}). So in our
system, for every prime p and all large enough d:
    b^(7/(80 d)) / const  <=  ln S_d  <=  b^(O(1/d)) + O(ln b)      (lower: p odd, [Lean 365]).
The shape exp(b^(Theta(1/d))) is tight for this family; no method can give omega(1/d) here.
Also [cited GIRS Thm 1]: without MOD gates the lower bound 2^(tw^(Omega(1/d))) was already
known for every graph (2019, d <= K log n / log log n, constant unstated). What Xiao's theorem
and 365 add for q = 2 is the MOD_p gates, p odd, and explicit constants; not the shape.
q = 3: no bounded-depth upper bound was found in a paper today. [mem] Tseitin mod q has
polynomial-size Frege proofs (counting mod q in Frege). If so, Q-FPS Cor. 3.2 with section 4
gives size 2^(O(k N^(O(l C/k)))) at depth k + 4 in our system: the same shape, conditional on
that [mem] fact. Left open otherwise.
In both cases the reason is the same and general: any formula with polynomial-size Frege
proofs has depth-d proofs of size exp(N^(O(1/d))) [cited FPS], so the threshold can only be
crossed by a formula family that is itself hard for Frege. No such candidate is known to us
with a proof technique attached.

## 6. The method (Q4) [by hand, on Lean statements]
- SP363.prop32 / prop32_width [Lean 363]: a CNF of width <= w with a local evaluation through
  degree D and dim U >= dim V / 2 has, for every d >= 1 and every refutation of depth <= d and
  size S in our system, D < max(100(p+1) a, a + w), a = ((p-1) ceil(4 ln(4S+4)))^d.
- Depth 1 is resolution (365 review), so for width 3 such a local evaluation implies, for every
  resolution refutation of size S: ln(4S+4) > (D/(100(p+1)(p-1)) - 1)/4. A PC degree bound D
  does not imply that: the size-degree relation gives only degree <= k + O(sqrt(n log S)), and
  that is tight [cited-2 LNSS on Galesi-Lauria]. So "local evaluation through D on half the
  space" is strictly stronger than "PC degree > D": a constant-width CNF with polynomial-size
  resolution refutations and PC degree far above log n has no such local evaluation beyond
  D = O(log n). [mem that the tight family has polynomial-size resolution refutations and not
  only PCR ones; the logic needs one such family.] It is a size-type measure. Direction: local evaluation ==> PC degree
  > D (apply the operators to a degree-D refutation of 1); not conversely.
- The 1/d decay is forced for the method used as a black box. On G_b with q = 2 the 364/365
  chain produces a local evaluation with D = floor(b^(7/80)/(2*10^11)) (inside the proof of
  gb_chain; not a separately named theorem; I did not re-read that part today), while section 5
  gives ln S_d <= b^(O(1/d)) + O(ln b). Any statement "local evaluation through D ==>
  ln S >= g(D, d)" must therefore have g(D, d) <= (2*10^11 (D+1))^(O(1)/d) + O(ln D): the
  exponent of D decays like 1/d. Proposition 3.2 has D^(1/d); only the constant in the
  exponent could improve.
- Where the loss enters in the proof: each layer of gates is replaced by a product of at most
  (p-1) t factors with t = ceil(4 ln(4S+4)), so degree at depth j is ((p-1) t)^j (paper,
  Section 3.2, "the degree at depth j is at most ((p-1)t)^j"). This is the Razborov-Smolensky
  loss, and for circuits it is matched by upper bounds [mem].

## 7. Answers
Q1: FPS Theorem 3.1; threshold exp(n^(omega(1/d))); constants unstated.
Q2: 365 has exponent (7/160)/d in N; it excludes polynomial size only for
    d <= about 0.04 ln N / ln ln N; a Frege consequence would need an exponent omega(1/d), and
    the fixed-polynomial reading T2 needs c > B C, which 0.044 does not meet.
Q3: no. For q = 2 the family has refutations of size exp(b^(O(1/d))) in our system
    [cited + by hand]; for q = 3 the same is conditional on a [mem] fact.
Q4: yes in the black-box sense of section 6.
All three expectations written in PLAN.md before reading were met; no surprise.
What is new here, as far as I can tell: nothing mathematically; the Lean derived rules and the
explicit depth table are ours, the rest is placing 365 against two refereed theorems.

## 8. Paragraph for PATHFINDING section 4 (for the coordinator)
- Depth threshold (366): by Filmus-Pitassi-Santhanam Thm 3.1 a depth-d lower bound
  exp(n^(omega(1/d))) for a CNF gives superpolynomial Frege lower bounds (never the converse).
  365's exponent is (7/160)/d in N, exactly the 1/d shape, and by Galesi-Itsykson-Riazanov-
  Sofronova Thm 19 Tseitin mod 2 on G_b has depth-d refutations of size exp(b^(O(1/d))) in our
  system too (three derived rules in Lean, translation by hand). So the decoder line cannot
  reach the threshold with Tseitin, and the local-evaluation method as a black box cannot beat
  D^(O(1)/d). The line's remaining value is the method on a formula that is hard for Frege;
  none is known. Depth 1, q = 3: BGIP Cor. 21 plus size-degree gives 2^(Omega(n)) resolution
  size on expanders (quoted).
