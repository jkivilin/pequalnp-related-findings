# SP379 stage 3 (lane A): threshold table and one sharpening attempt

First version ended 2026-12-20 10:45:46 UTC. Written by an AI model (Fable); not reviewed. Papers read as text only.
T n = line n of side-project346_workdir/papers/tr19-168/t.txt (CHOPRS, ECCC TR19-168);
D1 = side-project346_workdir/D1.md (quotes from Chen-Jin-Williams, MMW, Atserias-Mueller).
AM n = line n of side-project346_workdir/papers/arxiv_2503.24061.txt (Atserias-Mueller).
Result in one line: the table is in data/thresholds.yaml; the attempt does NOT reach NP for
frontier D, for a named reason; the one statement it produced (parity P in place of NQP) is
already a theorem of Atserias and Mueller in a stronger form (Section 4, found by the
review; I had re-derived it without recognising it, although project 370 had read it).

## 1. Table (data/thresholds.yaml has the same rows with 378 node ids)
| frontier | problem | proven | threshold | conclusion | gap | barrier |
|---|---|---|---|---|---|---|
| A | MKtP[n^c, 2n^c] | not in AC0 (T 170) | not in AC0-XOR[N^1.01] (T 162-163) | EXP not in NC1 | models differ | A1_O, oracle fan-in poly(n) (T 1502-1505) |
| B | MCSP[2^(n^(1/3)), 2^(n^(2/3))] | not in Formula[N^1.99] (T 189) | not in Formula-XOR[N^1.01] (T 184) | NQP not in NC1 | 1.99 / 3.01 as De Morgan formulas (T 215) | B1_O, fan-in N^eps (T 473-476) |
| C | MCSP[2^(n^(1/2))/10n, 2^(n^(1/2))] | not in Formula[N^1.99] (T 209) | not in N^0.01-Almost-Formula[N^1.01] (T 203) | NP not in NC1 | models differ | C1_O (T 1720-1723) |
| D | MCSP[2^sqrt n] | not in GapAND-Formula[N^1.99] (T 238) | not in GapAND-Formula[N^2.01] (T 228) | NQP not in NC1 (CHOPRS); parity P not in NC1 (AM Thm 25 at eps = 1, Section 4) | 1.99 / 2.01, same model (T 247) | D1_O, N^2 with fan-in N^o(1) (T 1777) |
| E | (n-k)-Clique | not in mP/poly (T 257) | not in AC0[m^1.01] (T 252) | NP not in NC1 | models incomparable | E1_O, one oracle gate (T 1891-1893) |
| MMW | search-MCSP^A[s] | nothing superlinear [mem] | no circuits of size N poly(s), depth poly(s) (D1 Q4.3) | NP not in P/poly | nothing proven in the model | oracle circuits for MCSP[s], not for the search version with oracle A (T 2866-2867) |
| CJW | sparse NP languages, all beta | explicit functions: 3.1n - o(n) (Li-Yang, refereed); 4n - O(log n) is claimed (Mishra-Santhanam, unrefereed) (D1 Sec. 3) | not in Circuit[n^(1+eps)] (D1 Q4.1) | NP not in Circuit[n^k], all k | 1 / (1+eps) | CJW Thm 3.4 (D1 Q4.2) |
| AM | n^(-eps)-Q, Q sparse in NP | not read | not in Formula[n^(1+2eps+o(1))] (D1 Q4.4) | NP not in Formula[n^c], all c | not determined | AM Cor. 23 (D1 Q4.5) |
| AM-MCSP | n^(-eps)-MCSP[2^sqrt l], every 0 < eps <= 1 | not in PFML[n^(2 eps - delta)] (AM Thm 10, AM 234) | not in PFML[n^(2 eps + delta)], sigma <= 2^(gamma l) (AM Thm 25, AM 739-740) | parity P not in NC1 | (2 eps - delta) / (2 eps + delta), same model, sharp for every eps | AM Cor. 23 (D1 Q4.5) |
| AM uniform | n^(-eps)-MCSP[sigma] | linear (370) | not in P-uniform-SIZE[n^(1+eps+delta)] (AM Thm 27, AM 794; Thm 11 has n^(1+eps+o(1))) | P != NP^(parity P) | 1 / (1+eps+delta) | none stated |
All conclusions are one-way implications from the threshold statement. Two rows have the
proven bound and the threshold in the same model: D (1.99 against 2.01) and AM-MCSP
(2 eps - delta against 2 eps + delta for every eps; PFML, probabilistic formulas with
one-sided error at most 1/4, AM 129-132, is GapAND_O(N)-Formula up to constants [per
review]). D is the case eps = 1 of AM-MCSP. Also, not read, from a search snippet reported
by the review [snippet, not read]: Chen-Jin-Williams, "Sharp threshold results for
computational complexity" (STOC 2020, ECCC TR20-065): "if MCSP[n^alpha] does not have
n^(2+eps)-size probabilistic formulas then parity P is not in NC1".

## 2. Why frontier D was chosen, and what blocks the size side [cited]
- From below: D1_O puts MCSP[2^sqrt n] in GapAND-O-Formula[N^2] with oracle fan-in N^o(1)
  (T 1777), so lower-bound techniques that localize stop at N^2 (377).
- From above: CHOPRS Theorem 59 (T 2219-2222): "MCSP[n^c, 2^((eps/alpha) n)] cannot be
  computed by oracle formulas F with SIZE_3(F) <= N^(2-eps) and adaptivity
  o(log N / log log N)". So thresholds obtained from oracle-formula constructions are
  blocked below N^(2-eps) for plain oracle formulas, in the Size_3 measure, with bounded
  adaptivity, and for that parameter range; not for GapAND and not in general. The paper
  itself notes the limit: "not every hardness magnification theorem needs to lead to an
  unconditional construction of efficient oracle circuits. (All the proofs that we know of
  produce such circuits though.)" (T 2868-2870).
So the size side is blocked for localizable lower-bound techniques and for
oracle-construction thresholds of that kind; "closed from both directions" in my first
version overstated it. The attempt is on the conclusion: NQP, not NP.

## 3. Reading of the proof of D1 (CHOPRS Theorem 25, T 1043-1100) [cited + by hand]
The proof, for N = 2^n and s = 2^(n^(1/3)) (for D: 2^sqrt n, "under a straightforward
adjustment of parameters", T 1040-1041, Remark 26 at T 1098):
 - S = the YES tables, m = |S| <= s^O(s) (T 1052). E_N is a linear code of constant rate and
   distance whose output bits are parities of input bits (Theorem 21, T 955-970).
 - T = c1 log m random code coordinates I give a hash H_I(x) of T bits that is injective on
   S (T 1054-1059).
 - L_check(I, w, i, z) "guesses an input y in {0,1}^N, and accepts if H_I(y) = w,
   MCSP[...](y) = 1, and E_N(y)_i = z. It is easy to see that L_check is in NQP"
   (T 1066-1067).
 - x is a YES instance iff L_check(I_good, H(x), i, E_N(x)_i) accepts for all i; a NO
   instance is rejected for a constant fraction of i (T 1068-1085). If NQP is in NC1 the
   b N checks become formulas of size N^o(1) over XOR leaves (T 1086-1097).
Why NQP [by hand]: the input of L_check has length l = O(T log N) = N^o(1), and the
guessed y has length N, which is quasi-polynomial in l (for s = 2^sqrt n: N = 2^((log s)^2)).
The proof needs l = N^o(1) so that "polynomial in l" is N^o(1) whatever the polynomial is.
Two ways to get NP instead, and what each costs:
 (i) Make l polynomially related to N (s = N^beta). Then the guess is polynomial and the
     class is NP, but "polynomial in l" is N^(c beta) with an unknown c, so the hypothesis
     is needed for a whole family with beta -> 0. This is exactly the shape of
     Chen-Jin-Williams Theorem 1.1 ("a family of languages {L_beta} ... for all beta",
     D1 Q4.1), whose conclusion is about NP. [cited for the shape; the reason is by hand]
 (ii) Keep l = N^o(1) and guess the circuit C of size s (description length at most l)
     instead of the table y. Then "MCSP(y) = 1" is free, but the two remaining tests are
     about the table of C: H_I(tt(C)) = w and E_N(tt(C))_i = z, each a parity of up to N
     values C(j). That is not polynomial time in l; it is a parity over exponentially
     many evaluations: a parity-P predicate.
Negative result for NP [by hand]: to stay in NP on route (ii) one needs a hash on truth
tables that (a) separates any two distinct functions of circuit size s, even when they
differ in one point, (b) costs little as a formula of the table bits, and (c) can be
evaluated on tt(C) in time polynomial in |C|. Reading T random positions satisfies (b) and
(c) but not (a); that is why the approximate versions of MCSP magnify to NP with thresholds
near N (Theorem 24 uses [OS18, Lemma 16] this way, T 1034). A distance-amplifying linear
code satisfies (a) and (b) but its output bits are sums over many table positions, which
is counting, not NP. Arithmetizing C itself gives (c) but depends on the circuit, not on
the function, so the formula side cannot compute it from the table. I found no hash with
all three and do not claim there is none.

## 4. The parity-P conclusion is a known theorem (found by the review)
What I wrote here first as a "candidate statement" (in CHOPRS Theorem 25, guess the
circuit and check the hash and code bits as parity-P predicates, so that NQP can be
replaced by NP^(parity P)) is Atserias-Mueller, arXiv 2503.24061v2, Theorem 25 [cited,
AM 739-766]: "For all reals delta, eps > 0 there is a real gamma > 0 such that for all
sigma with sigma(l) <= 2^(gamma l), if n^(-eps)-MCSP[sigma] is not in PFML[n^(2 eps + delta)],
then parity P is not in NC1." Its proof is the same idea, done properly: "We guess a
circuit C of size s with l inputs ... We thus have to check whether there is an odd number
of i in [n] such that C(i) D_(i u_j) = 1. But, since D is strongly explicit, this is a
parity-P property ... Thus, K is in NP^(parity P). Now argue: NP^(parity P) in
RP^(parity P) in P^(parity P)/poly in (parity P)/poly in NC1" (Valiant-Vazirani,
Adleman, parity-P^(parity P) = parity P).
- It is stronger than my version: the conclusion is parity P not in NC1 (equivalent, for
  non-uniform NC1, to NP^(parity P) not in NC1 by that chain), and it holds for every eps.
- At eps = 1 (where n^(-1)-Q is Q, AM 222 [per review]) and sigma = 2^sqrt l it is
  frontier D with conclusion parity P not in NC1.
- The three things I listed as needed are settled there or elementary: the strongly
  explicit object is their distinguisher (AM Theorem 17, used at AM 743-745, m <= n^11);
  membership time polynomial in l suffices; the conjunction of parity-P predicates and
  the Turing closure parity-P^(parity P) = parity P (Papadimitriou-Zachos 1983 [per
  review]) are standard.
- Credit: the result is Atserias and Mueller's. I re-derived the idea independently in
  this stage; the Opus review found the theorem. Project 370 had already quoted the Claim
  of this proof (370 NOTES Q2 (iv), correctly attributed to "Theorem 25, Claim") while
  mapping the UNIFORM Theorem 27, but did not record Theorem 25's own statement and
  conclusion; I did not connect the two. The match is with their non-uniform Theorem 25,
  not with the uniform theorem as my first version said.
So the sharpening attempt produced nothing new: NP is not reached (Section 3), and the
parity-P conclusion is in the literature. Nothing here bears on P versus NP.

## 5. For the 378 graph
data/thresholds.yaml: 10 frontier rows keyed by existing node ids; candidate nodes
parityp-not-nc1 (open) and am-mcsp-pfml threshold and lower-bound nodes; edges cited to
Atserias-Mueller Theorem 25 with status proven. Not merged into 378; the coordinator
decides.

## Limits
- Only CHOPRS was read for this stage; rows MMW, CJW, AM rest on the 346 and 370 quotes.
- Section 3's "why NQP" is my own reading of a proof SKETCH (the paper calls it one,
  T 1048). Section 4 rests on Atserias-Mueller Theorem 25 as printed; items marked [per
  review] were told to me by the reviewer and not read by me.
- No Lean, no computation.

Reviewed by another AI model (Opus); fixes applied 2026-12-20 10:51:43 UTC.

Note added 2026-12-20 11:57:58 UTC (stage 4 review): Section 3's explanation concerns CHOPRS Theorem 25. For the
Chen-Jin-Williams STOC 2020 thresholds the split between an NP-level and a parity-P
conclusion has a different reason (room n^eps against (log n)^f(n) for the kernel); see
STAGE4.md Section 2.
