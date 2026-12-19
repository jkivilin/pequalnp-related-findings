# Project 367 notes: Proposition 3.2 with a small good subspace

Labels: [Lean] = lean/Prop32Rho.lean, compiled today, standard axioms; [by hand] = my argument,
not checked by anyone else; [cited] = Xiao arXiv 2612.22450 text (papers of project 349);
[mem] = from memory. a = ((p-1) ceil(4 ln(4S+4)))^d throughout; "local evaluation" is
Definition 3.1 of the paper = SP362.LocalEval.

## 1. Result [Lean]
theorem SP363.prop32_rho: let F be a CNF of width <= 3 with a local evaluation (V, T, U) through
degree D over a field of characteristic p, U != 0, and let k >= 1 with dim V <= 2^k dim U. Then
every refutation of depth <= d (d >= 1) and size S in the Section 2.2 system satisfies
    D < (100(p+1) + (k-1)) a.
theorem SP363.prop32_rho_width: for width <= w,
    D < max((100(p+1) + (k-1)) a, k a + w).
theorem SP363.prop32_again: the statement of 363's prop32 (hypothesis dim V <= 2 dim U,
conclusion D < 100(p+1) a), proved from prop32_rho at k = 1 and nothing else of 363's last step.
The plan claimed (100(p+1) + k) a; the proved constant is one a better, so that k = 1 is exactly
Proposition 3.2.
Equivalent reading: with kappa = ceil(log2(dim V / dim U)) (kappa >= 1),
    a > D / (100(p+1) + kappa - 1).
The good subspace may be a 2^(-kappa) fraction of the space, and the bound keeps its strength
as long as kappa is small against D.

## 2. Proof [Lean; the same by hand]
M = words of length <= a, identity included; MY = span of the images of Y (SP363.wspan).
- U_0 = U, U_{j+1} = M U_j (itSpan). U <= U_j (le_itSpan).
- Set-dependence on U_j through degree D - j a (setDep_itSpan): a vector of M Y is a
  combination of words applied to vectors of Y; appending a word of length <= a on the right
  costs a degrees (363's SetDepAt.word). Induction on j.
- A polynomial operator f(T) that vanishes on U vanishes on U_j when deg f + j a <= D
  (kill_itSpan): on y in Y, f(T) w y = (f * w)(T) y = (w * f)(T) y = w f(T) y = 0, by 363's
  product rule (polyOp_mul_apply) twice. For clauses deg f_C <= |C| (totalDegree_fC_le).
- So (V, T, U_j) is a local evaluation through D - j a whenever w + j a <= D (iterLE).
- Pigeonhole (exists_small_growth): if dim U_{j+1} > 2 dim U_j for all j < k then
  dim U_k >= 2^k dim U + 1 > dim V. So some j < k has dim M U_j <= 2 dim U_j.
- 363's proof of Proposition 3.2 uses "dim V <= 2 dim U" in one place, MinGrowth.finrank_Z_le
  ("Testing U shows that 1 <= r <= 2", paper Section 3.1 [cited]). It needs only
  dim M U <= 2 dim U (finrank_Z_le_of_growth). prop32_core_gen is 363's prop32_core with that
  hypothesis; its body is 363's, one line changed.
- Apply prop32_core_gen to U_j with D' = D - j a >= D - (k-1) a. It needs (p+2) a <= D',
  12 a <= D' and a + |C| <= D'; all follow from D >= (100(p+1) + k - 1) a and D >= k a + w.
The paper cites Petridis for the minimum-growth choice and uses one step; this is the same
argument with the chain U_0 <= ... <= U_k in front. Whether the authors' own formalization has
it we cannot know (closed to us); the paper's text does not.

## 3. The padded instance [Lean] and what it does and does not show
padLE: add a summand V' on which every T_i is zero; the good subspace U x 0 has the same
dimension; dim (V x V') = dim V + dim V'. prop32_pad: if dim V + dim V' <= 2^k dim U then
D < (100(p+1) + k - 1) a. So the new hypothesis class is strictly larger than the old one.
It is a formal example only: padding can be removed by hand, and no formula is known to us that
has a local evaluation with a small good fraction and none with a large one.

## 4. Downstream [by hand; nothing changed in 362-365]
(a) Where the 1/2 enters the chain: SP362B.tseitin_local_eval takes "deltaS + deltaF <= 1/2" and
returns "dim V <= 2 dim U"; 363's chain and 364/365's gb_chain pass that on. With
prop32_rho the chain would accept "deltaS + deltaF <= 1 - 2^(-k)" at the price (k-1) a in L.
Porting it means editing the count in 362's file and re-assembling the 364/365 files on top
(18,000 lines of verbatim prefixes): a project of its own, not a few lines.
(b) What it would buy on G_b: nothing in the exponent with the proofs we have. Every failure
term of 365 is an upper bound on a failure probability (gapDelta is a Markov bound; its main
term 2 sqrt(2) b^(1 - gamma - theta/2) is above 1, hence empty, as soon as the gap exponent
gamma drops below 1 - theta/2, about 3/4). Allowing a failure budget close to 1 does not help
when the only available bound on that failure is already empty. A gain would need a LOWER
bound on the probability of a large gap (gap >= s b^(-2/3) with probability >= 2^(-k)), which
neither the paper nor 365 has. Heuristically, with such a bound, L ~ sqrt(gap b) could rise from
the ideal b^(1/6) toward b^(1/4) [by hand, rough, not checked]; and by 366 no exponent matters
for the Frege threshold on this family anyway.
(c) So I do not propose the port as project 368. The new statement matters for a formula where
only a small fraction of starting vectors can be made good; G_b is not one.

## 5. What a candidate formula must supply now (step 5)
For the method to give a size bound exp((D/(100(p+1) + kappa))^(1/d)) for refutations of depth d,
a CNF family needs:
1. constant clause width w (enters as k a + w);
2. operators T_i on a finite-dimensional space over characteristic p and a nonzero U on which
   words of length <= D depend only on their letter set and clause polynomials vanish;
3. kappa = log2(dim V / dim U) small against D. [new in 367: not "at most 1"]
Necessary conditions on the formula [by hand, on Lean statements]: PC degree over the field
above D (apply the operators to a refutation of 1; not formalized); at depth 1, resolution
size above exp(D/const)/O(n) (366, with the reviewer's correction); for every d, depth-d size
in the Section 2.2 system above the bound.
What kappa measures, by two extreme cases [by hand]:
- The trivial module. V = polynomials of degree <= D modulo the degree-D consequences of the
  clauses, T_i = multiplication, U = span of 1, when PC degree > D. This is not a local
  evaluation as it stands (multiplication leaves degree <= D), and any repair has
  dim V about N^D, kappa about D log2 N: the bound is empty. PC degree alone gives no size
  bound through this theorem, as it must not (366, section 6).
- Xiao's construction: kappa <= 1 from a decoder that is stable on most labelings.
Candidates:
- Any linear system mod q (Tseitin on any graph, random k-XOR mod q, the counting principles):
  polynomial-size Frege proofs [mem], so by Filmus-Pitassi-Santhanam the depth-d bound cannot
  beat exp(N^(O(1/d))) (366). Usable for AC0[p]-Frege, never for the threshold.
- Pigeonhole: polynomial-size Frege proofs (Buss, quoted inside FPS), so the same ceiling;
  AC0[p]-Frege lower bounds for it are open [cited GIRS introduction for AC0[2]: "which are
  unknown at the moment"; that sentence is from 2019 and about any formula]. No operator family
  is known to us; the construction for Tseitin uses the abelian gauge symmetry of flows, and
  pigeonhole has none.
- Formulas believed hard for Frege (random k-CNF, generator tautologies, truth-table
  formulas) [mem for the list]: no structure that suggests operators with property 2. For
  random 3-CNF even depth-2 AC0[p]-Frege is recent and needs width log n (Conneryd, arXiv
  2610.40397, title only read in 345).
Answer to the question 366 left: no candidate. What changed is the requirement, from a large
good fraction to a small one.

## 6. Paragraph for PATHFINDING section 4 (for the coordinator)
- Small good subspace (367, Lean): Proposition 3.2 holds with dim V <= 2^k dim U in place of
  dim V <= 2 dim U, bound D < (100(p+1) + k - 1) a (prop32_rho; k = 1 is prop32). The method
  therefore needs a 2^(-k) fraction of good starting vectors, k small against D/a. No use on
  G_b with present proofs (the gap bound is an upper bound on failure, empty where it would be
  needed); no candidate formula beyond linear systems is known. Not in the paper's text; the
  authors' formalization is closed to us.
