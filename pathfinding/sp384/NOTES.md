# SP384 notes: range avoidance and near-maximum circuit lower bounds

Fable (AI model). First pass 2026-12-20, extended in several passes to 2026-12-21 09:10:50 UTC;
reviewed as a whole by another AI model (Opus) on 2026-12-21, fixes applied.
A reading project: statements, overviews and proof sketches. NO proof in any of these
papers was checked by me.
Sources (papers/ = fetched by me from arXiv; papers/user-supplied/ = attached by the user,
see SOURCE.md there), with the short names used in citations "NAME line":
 R  2309.12912.txt   Chen-Hirahara-Ren (arXiv v1): abstract, Sec. 1.1, parts of 1.2, 1.4.2.
 L  2310.17762.txt   Li (arXiv v2): abstract, Sec. 1.1.
 J  3778166.txt      Chen-Hirahara-Li-Ren, J. ACM 2026 (merged version): abstract, two passages.
 K  205500a443.txt   Korten, FOCS 2021: Sec. IV (Theorem 8 with proof sketch, Theorem 11, Cor. 2).
 RSW rsw22-focs.txt  Ren-Santhanam-Wang: abstract, Theorems I.4, I.5, II.1.
 W  williams-acc-journal.txt  Williams, ACC lower bounds: abstract, barrier remarks.
 M  18m1195887.txt   Murray-Williams: abstract, Lemmas 1.2-1.3, Theorems 1.4-1.6.
 B  1270D.txt        Buhrman-Fortnow-Thierauf: abstract, Theorems 3.4, 4.1, 4.2.
 A  aar05.txt        Aaronson, Oracles are subtle: abstract, introduction.
 Wilson 1985 (wilson85-jcss.pdf, pages 169-175 as images): Theorems 3.1-3.3, definitions.
 KP document.txt     Korten-Pitassi TR24-076: abstract, one passage.
 RW 2607.09963v1.txt Ren-Williams 2026: front matter, Theorem 1.1, Appendix A statement.
 CG 2611.07972v1.txt Chukhin et al. 2026: front matter, Theorem 1, AI-use statement.
 ILW 3564246.3585187.txt Ilango-Li-Williams: abstract, Theorems 1-2, two passages.
 CL 2023-1894.txt    Chen-Li: abstract.   RWZ 2511.14061.txt Ren-Wang-Zhong: abstract.
 CHuR 2511.14038.txt Chen-Hu-Ren (algebrization): abstract.
 S  825-3315-1-PB.txt Korten's survey: Section 8 (open problems).
 Filed, not read beyond the first lines: Vyas-Williams; Chen-Lu-Oliveira-Ren-Santhanam;
 Jerabek; Heller; Aaronson-Wigderson is not in hand.
Labels: [cited] at the line; [by hand]; [mem] not read; [per review].

## 1. The chain, exact statements
- Before [cited, R 84-87]: the smallest class known to need exponential circuits was
  Delta_3 E = E^(Sigma_2 P) (Miltersen-Vinodchandran-Watanabe); for smaller classes only
  "half-exponential" bounds. Open Problem 1.1 (R 94-95): "Can we prove that Sigma_2 EXP is
  not in SIZE[2^(eps n)] ..., or at least show a relativization barrier ...?"
- Chen-Hirahara-Ren [cited]: Theorem 1.2 (R 144-145): "Sigma_2 E is not in SIZE[2^n/n] and
  (Sigma_2 E cap Pi_2 E)/1 is not in SIZE[2^n/n]. Moreover, they hold in every relativized
  world." Theorem 1.3 (R 148): "S_2 E/1 is not in SIZE[2^n/n]", relativizing. Corollary
  1.4 (R 155): ZPE^NP/1. One bit of advice; the lower bound holds for infinitely many
  input lengths (plain non-membership). Circuit model: general Boolean circuits, size
  2^n/n, "near-maximum". Also Corollary 1.7 (R 208-210) against TIME[2^(kn)] with
  2^n - alpha(n) bits of advice.
- Algorithmic form [cited, R 183-189, abstract R 23-26]: an "unconditional zero-error
  pseudodeterministic algorithm with an NP oracle and one bit of advice (FZPP^NP/1) that
  solves the range avoidance problem infinitely often"; consequences for Ramsey graphs,
  rigid matrices, extractors, codes.
- Li [cited]: Theorem 1.1 (L 90-92): "There is a single-valued FS_2P algorithm A: when given
  any circuit C : {0,1}^n -> {0,1}^(n+1) as input, A(C) outputs y_C" outside the image, for
  ALL n. Theorem 1.2 (L 107): "S_2 E is not in i.o.-SIZE[2^n/n]. Moreover, this holds in
  every relativized world": almost-everywhere, no advice. Corollaries 1.3-1.4 (L 110-111):
  ZPE^NP and Sigma_2 E cap Pi_2 E. Theorem 1.5 (L 121-123): a single-valued FZPP^NP
  algorithm for range avoidance.
- Class picture [cited, R 149-152]: E^NP is inside S_2 E, which is inside ZPE^NP, inside
  Sigma_2 E cap Pi_2 E; "under plausible derandomization assumptions ... all three classes
  simply collapse to E^NP".
- 2026 preprints: see Section 3b (Ren-Williams, E^prMA/1; Chukhin et al., a win-win for
  NE, marked claimed).

## 2. The mechanism [cited from R's overview; my wording]
- Range avoidance: given a circuit C from n bits to more bits, output a string outside its
  image. Hard truth tables are a special case (the circuit that maps a small circuit
  description to its truth table), so an algorithm for range avoidance in a class gives a
  hard language in the corresponding exponential class (R 255-275, footnotes).
- Single-valuedness (R 262-267): guessing a hard truth table and verifying it with an NP
  oracle is easy, but "different accepting computational paths ... would output different
  hard truth tables"; a construction must "define some particular string".
- Korten's reduction (R 363-373): "a P^NP-computable algorithm Korten(C, f) that takes as
  inputs a circuit C : {0,1}^n -> {0,1}^(2n) and a string f ... The guarantee is that if the
  circuit complexity of f is sufficiently larger than the size of C, then the output y is
  not in the range of C." Inspired by Jerabek's work on the dual weak pigeonhole principle
  in bounded arithmetic.
- Iterative win-win (R 277-296, after Chen-Lu-Oliveira-Ren-Santhanam): a sequence of input
  lengths n_0 < n_1 < ... with n_(i+1) = n_i^beta; a brute-force algorithm at n_0; at each
  step either the current algorithm's output is already hard enough to feed Korten's
  reduction at the next length (a faster algorithm there), or it is not, which itself
  yields a win. Success at one length of each sequence: hence "infinitely often" and the
  one advice bit in R; Li removes both by a different single-valued FS_2P algorithm.

### 2b. Read from the sources themselves (2026-12-21 02:17:55 UTC)
K = papers/user-supplied/205500a443.txt (Korten, FOCS 2021); RSW = rsw22-focs.txt; W =
williams-acc-journal.txt. Statements and proof sketches read; details not checked.
- Korten, Section IV title: "Constructing hard truth tables is complete for APEPP" under
  P^NP reductions; "the core of this theorem was originally proven by Jerabek ... the main
  construction ... dates back further to the work of Goldreich, Goldwasser, and Micali"
  (K 913-929). Theorem 8 (K 931-933): for an oracle A and eps > 0 with eps-Hard^A total,
  "Empty^A reduces in polynomial time to Hard^A under A-inverter reductions".
  Proof sketch (K 934-1000), the combinatorial core for the Lean step:
  (i) from C : {0,1}^n -> {0,1}^(2n) build C* : {0,1}^n -> {0,1}^(2^k n) by applying C
      along a full binary tree of depth k (the GGM tree);
  (ii) every string in the range of C*, read as a truth table on log n + k variables, "can
      be computed by an A-oracle circuit of size O(|C| k)" (follow one root-to-leaf path:
      k copies of C and a left/right selector); so a hard enough truth table is OUTSIDE
      the range of C*;
  (iii) given y outside the range of C*, walk back from the leaves: "test if any
      consecutive 2n-bit block of y is outside of the range of C. If none of them are,
      then we find a preimage for all blocks ... and continue"; reaching the root would
      give x with C*(x) = y, impossible; so some block is outside the range of C. At most
      2^k inverter calls. The NP oracle is used only as the inverter.
  Theorem 11 (K 1042-1045): a language in E^(Sigma_(i+1)) with Sigma_i-circuit complexity
  2^Omega(n) exists "if and only if" there is a Delta_(i+2) algorithm for Empty with
  Sigma_i-oracle circuits; for i = 0: exponential lower bounds for E^NP are EQUIVALENT to
  a P^NP algorithm for range avoidance. [by hand] Type: a "language of circuit
  complexity 2^Omega(n)" from an algorithm that works on every input is of the
  almost-everywhere kind; this matters for the type rule in Section 4. Corollary 2 (K 1115-1117): worst-case hardness
  amplification in E^NP from 2^Omega(n) to near-maximum.
- Ren-Santhanam-Wang (abstract, RSW 24-45; Theorems I.4, I.5, II.1): range avoidance for
  weak circuit classes; a framework "generalising Williams's connections between
  circuit-analysis algorithms and circuit lower bounds" that solves C-Avoid in FP^NP from
  circuit-analysis data structures; "circuit lower bounds for E^NP are equivalent to
  circuit-analysis algorithms with E^NP preprocessing" (RSW 40-41), in both
  infinitely-often and almost-everywhere settings (RSW 43-44). Theorem I.5 restates the known E^NP versus ACC0 lower
  bound (their [16]) as an FP^NP range-avoidance algorithm for the ACC0 truth-table map.
  This is the bridge between the two lines of this project: the algorithmic method IS
  range avoidance for restricted classes, solved in FP^NP by non-relativizing means.
- Williams (W abstract; W 364-378): NEXP has no polynomial-size non-uniform ACC circuits;
  E^NP has no ACC circuits of size 2^(n^o(1)). On barriers, in his words: natural proofs:
  hedged, "Intuitively, we circumvent the natural proofs barrier ... because of the use
  of diagonalization", and "it is hard to formally rule out that a proof cannot possibly
  be made natural" (W 364-372) (reliance on completeness of
  Succinct 3SAT); and the approach "definitely avoids relativization and algebrization
  because there are oracles A relative to which NEXP^A is in ACC^A, and even" with the
  algebraic extension of A (credited to Aaronson, personal communication); "the lower
  bounds rely on a more efficient ACC SAT algorithm which uses non-relativizing
  properties of ACC circuits".
[by hand] Picture after this reading: near-maximum bounds by relativizing means stop at
S_2 E (Wilson's oracle); below it, at E^NP and NEXP, every known bound is for a restricted
circuit class and comes from a circuit-analysis algorithm for that class, which is where
the non-relativizing input enters. Korten's Theorem 11 says the general E^NP problem is
exactly deterministic range avoidance with an NP oracle.

## 3. Why it stops where it does
- Toward E^NP [cited, R 196-199]: the result "is tantalizingly close to an infinitely-often
  FP^NP algorithm for Avoid ... However, since an FP^NP algorithm for range avoidance would
  imply near-maximum circuit lower bounds for E^NP, we expect that it would require
  fundamentally new ideas to completely derandomize our algorithm."
- Relativization [cited; checked 2026-12-20 15:39:52 UTC, the [mem] claim of the first pass is
  replaced]. "Our proofs relativize" (R 27; "in every relativized world" in every theorem;
  L 107-108 "our results fully relativize"). Neither R nor L states an oracle limiting
  the method (grep for "oracle", "Wilson": nothing of that kind). The limit is in
  Aaronson, "Oracles Are Subtle But Not Malicious", arXiv cs/0504048 (papers/aar05.txt,
  A n; abstract and introduction read):
  - A 57-59: "Wilson [40] gave relativized worlds where NP and P^NP have linear-size
    circuits. Since the results of Kannan and Bshouty et al. relativize, this suggests
    that new techniques will be needed". (Wilson, "Relativized circuit complexity", JCSS
    1985, A 1257; not read.)
  - A 75-83: "an oracle relative to which PP has linear-size circuits", and "an oracle
    relative to which PEXP (the exponential-time version of PP) has polynomial-size
    circuits, and indeed P^NP = parity-P = PEXP"; this
    "subsumes ... Buhrman, Fortnow, and Thierauf giving an oracle relative to which
    MA_EXP is in P/poly, and ... Buhrman et al. giving an oracle relative to which
    P^NP = NEXP"; and A 617: "hence PEXP is in P/poly by a padding argument".
  [by hand; CORRECTED 2026-12-20 15:40:45 UTC after a flag from the coordinator] My first version
  derived "E^NP is inside EXP^NP, inside PEXP" from "P^NP is in PP". That is WRONG:
  P^NP in PP is not known (only P^NP[log] in PP is; Beigel has an oracle with P^NP not in
  PP, which Aaronson's own text mentions at A 80-81). What does hold in every relativized
  world: NEXP is inside MA_EXP, inside PEXP (MA in PP, padded). So relative to Aaronson's
  oracle (or the Buhrman-Fortnow-Thierauf one) NEXP and MA_EXP have polynomial-size
  circuits, while S_2 E does not: no relativizing argument gives a superpolynomial bound
  for NEXP or MA_EXP. For E^NP and EXP^NP Aaronson's oracle does not decide the matter
  (P^NP = PEXP there does not transfer to E^NP by padding); Wilson's oracles do, see the
  next paragraph.
  [cited; SETTLED 2026-12-20 15:57:01 UTC from Wilson's paper, supplied by the user:
  papers/user-supplied/wilson85-jcss.pdf, pages 169-175 read as page images]
  Wilson, "Relativized Circuit Complexity", JCSS 31 (1985), p. 175:
  "Theorem 3.1. There exists B, Delta_2^(P,B) in SIZE^B(2n + o(n))."
  "Theorem 3.2. There exists B, Delta_2^(EXT,B) in the union over c of SIZE^B(cn), where
  EXT denotes functions of the form 2^O(n)."
  "Theorem 3.3. There exists B, Delta_2^(EXP,B) in POLY-SIZE^B, where EXP denotes
  functions of the form 2^(n^O(1))."
  Definitions (p. 171-173): Delta_2^(T(poly)) is deterministic time T(poly) with an
  oracle for the NP^B-complete set K(B); circuits are relativized, with oracle gates
  (SIZE^A). So Delta_2^EXT is E^NP and Delta_2^EXP is EXP^NP: relative to Wilson's
  oracles E^NP has LINEAR-size circuits and EXP^NP polynomial-size circuits. With Li's
  theorem (S_2 E has no circuits of size 2^n/n infinitely often, in every relativized
  world) this gives: no relativizing argument yields even a superlinear bound for E^NP or
  a superpolynomial one for EXP^NP, and the gap between S_2 E and E^NP is a
  relativization barrier. So the first-pass sentence was right in substance; my by-hand
  derivation of it via "P^NP in PP" was wrong and is withdrawn above. Model check [per review, 2026-12-20 18:55:32 UTC; the page
  facts read by me]: Wilson's Delta_2^(EXT,B) is E^(NP^B) (K(B) with a unary step bound
  is NP^B-complete; the journal version reads it the same way, next paragraph). Wilson's
  SIZE counts EDGES (p. 172: "each alpha_n has no more than t(n) edges"), so an oracle
  gate of fan-in k costs k; that is the most demanding measure, so his linear bound
  carries over to gate-count or wire-count conventions for SIZE^A, whichever Li and the
  journal version use (their definition still unread by me).
  Wilson also notes (p. 170) that his oracle shows Kannan's bound for Sigma_2 cap Pi_2
  cannot be brought down to Delta_2 by a relativizable proof.
  [cited; 2026-12-20 16:09:04 UTC] The authors say the same in the merged journal version (Chen, Hirahara,
  Li, Ren, J. ACM 73(1), Article 4, 2026; papers/user-supplied/3778166.txt = J; supplied
  by the user; abstract, lines 168-180 and 228-240 read): "since an FP^NP algorithm for
  Range Avoidance would imply near-maximum circuit lower bounds for E^NP for which
  relativisation barrier was known [25, 57], we expect that it would require
  fundamentally new ideas" (J 172-175), where [57] is Wilson 1985 and [25] is Heller
  1986 (J 1052, 1125). So my reading of Wilson's Delta_2^EXT as E^NP agrees with theirs.
  Follow-ups listed there (J 230-240, not read themselves): Korten-Pitassi (reduction
  to the Linear Ordering principle; near-maximum bound for a class LE_2);
  Gajulapalli-Li-Volkovich (O_2 P requires n^k-size circuits for every k); Chen-J. Li-
  Liang (near-maximum bound for AM_EXP with 2^(n^eps) advice). The journal abstract
  states the S_2 E bound "on every input length" and "Our proofs relativise".
- So going below S_2 E needs a non-relativizing ingredient. The 2026 abstract 2607.09963
  uses the PCP theorem to reach E^(prMA)/1 (Section 3b); the Williams line (Sections 2b,
  3a) is non-relativizing through easy-witness lemmas and satisfiability algorithms, and
  reaches restricted circuit classes only.
- Missing-String, and "strong" range avoidance [cited; 2026-12-20 16:13:49 UTC]. Korten and Pitassi, ECCC
  TR24-076 (papers/user-supplied/document.txt = KP; abstract and KP 250-262 read): "Li's
  result showed that quasipolynomial size depth-3 circuits for this problem actually do
  exist, solving the original question of Vyas and Williams in the positive" (KP
  256-258). So the question that CHR left open in their Section 1.4.2 (quoted in Section
  5 below as a possible compute target) was closed by Li's algorithm. Negative side
  (abstract): "the algorithms developed in [CHR24, Li24] cannot be extended to Strong
  Range Avoidance", by a black-box separation; and with the list of length N - 1 instead
  of N/2, "depth-3 circuits require exponential size" (KP 258-260). Positive side: a
  reduction from range avoidance to the Linear Ordering Principle; its exponential class
  LE_2 "requires 2^n/n size circuits" and its polynomial class contains MA.
- Algebrization, natural proofs: not discussed in the parts read. [by hand] The bounds are
  for very large classes by diagonalization-like constructions, where natural proofs does
  not apply in the usual form.
- Toward NP: nothing here is about NP itself. E-type classes with an NP oracle are far
  above NP; near-maximum bounds for E^NP would be the next step and are open [cited above].

### 3a. Buhrman-Fortnow-Thierauf and Murray-Williams, statements (2026-12-21 06:17:40 UTC)
B = papers/user-supplied/1270D.txt (scan; text layer imperfect); M = 18m1195887.txt.
Abstracts and theorem statements read; proofs not.
- Buhrman-Fortnow-Thierauf, "Nonrelativizing Separations" (CCC 1998). Abstract: "we show
  that there exist languages in MA_EXP, a one-round Merlin-Arthur game with an
  exponential-time verifier, that cannot have polynomial-size circuits ... On the other
  hand, we then create a relativized world where every MA_EXP language has
  polynomial-size circuits". Theorem 3.4 (B 358): MA_EXP not in P/poly; Corollary 3.5
  for MA_EXP cap coMA_EXP; Corollary 3.6: PEXP not in P/poly. Theorem 4.1 (B 312): an
  oracle A with MA_EXP^A inside P^A/poly. Theorem 4.2 (B 513): a relativized world
  where MIP_EXP is inside P/poly, P^NP and parity-P at once. The lower bound rests on
  Kannan's theorem (their 3.1) and a Babai-Fortnow-Nisan-Wigderson collapse (their 3.2),
  i.e. on interactive-proof results, which is where relativization fails.
  Consequence for Section 3, now from the primary source: NEXP is inside MA_EXP, so the
  oracle of Theorem 4.1 gives NEXP small circuits too.
- Murray-Williams (SIAM J. Comput. version). Lemma 1.2 (M 163-164): "if NP is in
  SIZE[n^k], then every L in NP has witness circuits of size at most n^(c k^3)"; Lemma 1.3:
  the analogue for NQP = NTIME[n^(log^O(1) n)]. This is the step beyond Williams: the
  Impagliazzo-Kabanets-Wigderson easy witness lemma "only held for larger
  nondeterministic classes such as NEXP" (abstract, M 33-36). Theorems 1.4-1.5 (M
  205-213): a nondeterministic Gap-C-Unsat algorithm in time O(2^((1-eps)n)) for
  2^(eps n)-size circuits gives, for every k, a language in NTIME[n^(c k^4/eps)] without
  n^k-size C-circuits; the quasi-polynomial analogue for NQP (Theorem 1.5; per review its quantifier
  order is for-all-k-exists-c, unlike 1.4; the extraction of that statement is broken
  and I could not confirm it from the text layer). Theorem 1.6 (M 243-246):
  a problem in NTIME[n^(log^e n)] without depth-d n^(log^c n)-size AC[m] circuits, even
  with that many threshold gates at the bottom.
  [by hand] So the algorithmic method now scales down to NP itself in principle:
  Theorem 1.4 turns a 2^((1-eps)n)-time unsatisfiability-gap algorithm for a class C
  into fixed-polynomial lower bounds for NP against C. For general circuits that
  algorithm is the open part. This is the closest this reading comes to NP.

### 3b. The two 2026 preprints: statements and status (2026-12-21 04:17:55 UTC)
Both are arXiv v1 preprints; I found no sign of refereeing in either file. Read: front
matter, main theorem, the passages quoted. Proofs NOT read; neither result is checked.

RW = papers/user-supplied/2607.09963v1.txt. Hanlin Ren (IAS) and Ryan Williams (MIT),
dated July 14, 2026. No statement of AI use found (searched the text; acknowledgments
RW 1451-1453 thank four people). No AI use stated.
- Theorem 1.1 (RW 153): "There is a function in E^prMA/1 that requires circuits of
  Omega(2^n/n) size", even for "smart" reductions that query only inside the promise.
  Plain (not almost-everywhere), one advice bit, promise oracle.
- Relation to the barrier, in their words: Buhrman-Fortnow-Thierauf's MA_EXP bound is
  half-exponential and "provably does not relativize: they give an oracle relative to
  which MA_EXP has small circuits. However, for the slightly larger class E^prMA ...
  there is a relativizing proof of a half-exponential circuit complexity lower bound"
  (RW 131-138); and "non-relativizing techniques such as the PCP theorem are crucial to
  our proofs" (RW 1296-1298). Also: S_2 E is inside E^prAM [their CR11], so E^prAM was
  already covered by CHR/Li (RW 165-167).
- Position [corrected after review, 2026-12-21 06:55:40 UTC]: E^NP is inside E^prMA, which is inside
  E^prAM [by hand]; S_2 E is inside E^prAM [cited, RW 167 and 1759-1760: Chakaravarthy-
  Roy, S_2 P inside P^prAM, padded]. No inclusion between S_2 E and E^prMA is stated in
  what I read, so E^prMA is NOT KNOWN to be below S_2 E; it is a second class above
  E^NP, reached by a non-relativizing proof. If prMA = prNP, then smart-E^prMA/1 is
  inside E^NP/1 and the theorem would give E^NP/1. (My first version said "under
  derandomization, prMA in P"; that would imply P = NP and was wrong.) Appendix A
  (RW 1753-1757): a RELATIVIZING half-exponential bound, Theorem A.1, for E^prMA; the
  authors call it "unclear" whether that relativizing half-exponential bound can be
  proved for smart-E^prMA/1 (RW 1771). I had misread this as being about a
  near-maximum bound.

CG = papers/user-supplied/2611.07972v1.txt. Chukhin, Gajulapalli, Golovnev, Mihajlin,
arXiv 5 Nov 2026. AI INVOLVEMENT STATED BY THE AUTHORS (CG 562-566): "We used AI tools
substantially in obtaining these results ... the model GPT 6 Astra suggested Theorem 2,
found and proved Theorem 3 ... Theorem 1, together with the zero test of Theorem 5, was
found by Claude Opus 5.5 in an automated research session." So: human-authored paper
with AI-found main theorem, unrefereed: to be treated as CLAIMED.
- Theorem 1 (CG 288-290): "At least one of the following holds: 1. NE is not in
  SIZE[2^n/(2n)]; 2. VP^0_Z != VNP^0_Z" (constant-free classes over the integers).
  Their remarks (CG 291-309): alternative 1 "resolves Open Problem 1, and by padding it
  implies NP not in SIZE[n^k] for every constant k"; alternative 2 follows from
  VP_F != VNP_F for any single field, or from PP not in P/poly; "Both alternatives ...
  are far beyond current techniques".
- [by hand] Relation to the barrier: NE is inside E^NP, so by Wilson's oracle alternative
  1 cannot be proved by a relativizing argument. The disjunction is consistent with
  that: it is a win-win of Kabanets-Impagliazzo type (their own description), where an
  identity test is the non-relativizing input, and it proves neither alternative. It is
  a conditional link "VP^0_Z = VNP^0_Z implies NE needs near-maximum circuits", not a
  lower bound. VP != VNP stays a claim/hypothesis in our rules, never a premise.

### 3c. Hardness of range avoidance, algebrization, open problems (2026-12-21 09:02:19 UTC)
- What is ruled out, and for which algorithms. Ilango-Li-Williams (ILW abstract, 47-55):
  "under the existence of subexponentially secure indistinguishability obfuscation ...
  polynomial-time deterministic algorithms for Avoid imply NP = coNP". Theorem 1 (ILW
  301-304): assuming NP != coNP and iO with JLS-security, for all c there is k >= c with
  no deterministic polynomial-time algorithm for Avoid on n^k-size circuits with n^c
  outputs. This is about algorithms WITHOUT an NP oracle. For algorithms WITH one, the
  same paper recalls (ILW 104-110): "Korten shows that Avoid is in FP^NP if and only if
  E^NP does not have 2^o(n)-sized circuits infinitely often, so finding a deterministic
  algorithm for Avoid with a SAT oracle is equivalent to proving circuit lower bounds".
  (ILW's paraphrase reads naturally as the almost-everywhere type, consistent with
  Section 2b; it is not Korten's wording.) ILW abstract 57-60 [per review; read by me]:
  "Assuming subexponentially secure iO and coNP is not infinitely often in AM, we show
  that Avoid has no deterministic polynomial-time algorithm even when we are allowed
  O(1) queries to an oracle that can invert the given input circuit"; that inverter is
  exactly the oracle Korten's walk back uses (there with polynomially many queries).
- Chen-Li (CL abstract): "under plausible cryptographic assumptions ... both the range
  avoidance problem and the remote point problem cannot be efficiently solved by
  nondeterministic search algorithms, even when the input circuits are as simple as
  constant-depth circuits". Ren-Wang-Zhong (RWZ abstract): "the existence of demi-bits
  generators implies Avoid is hard for nondeterministic algorithms", also for
  constant-degree polynomials over F_2; and the dual weak pigeonhole principle is
  unprovable in PV_1, assuming demi-bits generators secure against AM/O(1) (RWZ 39).
  [by hand] So the "constructive" barrier asked for in the task is this: conditionally,
  range avoidance has no efficient deterministic or nondeterministic algorithm, so the
  NP oracle (or the second quantifier) in all the positive results is needed, not an
  artefact; for deterministic algorithms the assumption includes NP != coNP. None of
  these results says anything against FP^NP algorithms with polynomially many queries,
  which is the E^NP question itself.
- Algebrization. Chen-Hu-Ren (CHuR abstract): several lower bounds that beat
  relativization (Buhrman-Fortnow-Thierauf, Vinodchandran, Santhanam) "remain subject to
  the algebrization barrier". New barriers, by communication complexity of an XOR
  variant of Missing-String: an oracle with multilinear extension under which PostBPE
  has linear-size circuits infinitely often; one under which BPE has linear-size
  circuits at all lengths; and for every super-half-exponential h an oracle under which
  a natural subclass of MA_E has h(n)-size circuits, which "suggests that half-exponential
  might be the correct barrier for MA_E circuit lower bounds w.r.t. algebrizing
  techniques". Williams's remark that his method avoids algebrization is in Section 2b.
  Not read: Aaronson-Wigderson itself; whether the range-avoidance proofs algebrize is
  moot, since they relativize.
- Korten's survey, Section 8 (S 1461-1560), open problems in his words: Problem 2: "Can
  we reduce C-Avoid to constructing C-hard truth tables for any class C smaller than
  P/poly?" The reduction "fails for depth-restricted circuit classes ... precisely
  because of the depth cost inherent in the repeated composition"; a positive answer
  for AC0 plus boosting parity's bound "would imply the breakthrough EXP^NP not in NC1".
  Problem 3: "Is Avoid NP-hard under polynomial time Turing reductions? ... Is there an
  oracle relative to which Avoid is in FP but P != NP?" He notes that refuting a
  positive answer to Problems 1-2 unconditionally would need P != NP.

## 4. Relation to our earlier work
- 342 [ours]: Lean proofs of 52 statements in the hub's NEXP subtree (side-project342_workdir/
  DONE.md); the hub also has NEXP in P/poly implies EXP in MA (the Impagliazzo-Kabanets-
  Wigderson half), per pnp-tools/TASK-TYPES.md line 1340.
- Discussion #222676 (pjscruggs) [ours, same line of TASK-TYPES.md]: a request for help on
  NEXP not in P/poly "via graph tables". [by hand] The results read here do not help that
  target directly: they relativize, and NEXP not in P/poly cannot be proved by a
  relativizing argument, by the oracles cited in Section 3 (Aaronson, Buhrman-Fortnow-
  Thierauf, Wilson).
- The "Williams bottleneck" [mem + ours]: NEXP not in ACC0 is proven, NEXP not in NC1 or
  P/poly is open (378 map nodes nexp-not-acc0, nexp-not-nc1, nexp-not-ppoly). The range-
  avoidance line attacks from the other side: maximal SIZE, but classes with two
  quantifier alternations. A meeting point would be E^NP with large circuits or NEXP with
  weak circuits beyond ACC0; neither follows from what was read.
- For the 378 map: candidate nodes s2e-not-io-size-max (proven, cited L 107),
  sigma2e-not-size-max (proven, R 144), enp-not-size-max (open). Edges only between
  nodes of the SAME type [corrected after review]: within the almost-everywhere type
  ("not in i.o.-SIZE"), enp => s2e => zpenp => sigma2e-cap-pi2e; likewise within the
  plain type ("not in SIZE", hard infinitely often). Across types only almost-everywhere
  => plain for the same class. In particular a plain bound for E^NP would NOT give the
  almost-everywhere S_2 E node.

## 5. One concrete, measurable step
Formalize Korten's reduction as a combinatorial lemma in Lean, with range avoidance
defined in the hub's style: for C : {0,1}^n -> {0,1}^(2n) and a string f of length 2^k n,
build the binary tree of preimages; either some node has no preimage (and then a string
outside the image is found among at most 2^k candidates) or f is computed from the root by
k applications of C, i.e. has a circuit of size about k |C|. Statement and proof are
elementary; the P^NP search is not modelled, only the dichotomy. The exact form is now
read (Section 2b, Korten Theorem 8). Expected outcome, stated in the first pass before
any Lean was written: a few hundred lines of Lean, no new mathematics; value: a checked
definition of range avoidance and of the reduction,
reusable for hub cards on explicit constructions.
An alternative considered in the first pass (exact small cases of the Missing-String
problem) is dropped: the asymptotic question is settled (Section 3), so small cases would
be numerology only.

## 6. The Lean step, done (2026-12-21 09:06:45 UTC)
lean/KortenCore.lean (362 lines with watermark, sha256 8b1a1518026a360d... (lean/SHA256SUMS)), `import Mathlib` only, compiled
from pequalnp-proofs/lean with lake env lean under fate: exit 0; no sorry, no native_decide;
the seven `#print axioms` lines are within [propext, Classical.choice, Quot.sound]
(lean/KortenCore.out). Reviewed by another AI model (Opus) [per review]: the model is
sound (term size only overcounts; free fan-out arises only through wire and seq, as in
DAG circuits; the by-hand equivalence holds in both directions); the hypotheses hC, hs,
hn were instantiated on a toy map; `hard` fails at k = 1, so it is a real constraint.
Statements [Lean]:
- Avoids C y: y is outside the range of C. exists_avoids: a map into a larger finite type
  has an avoiding point (pigeonhole; totality of the search problem).
- leaf C x p, InRangeStar C k y: the tree extension C* of C : alpha -> alpha x alpha, for
  any type alpha; a labelling y of paths is in the range of C* at depth k if some root x
  reproduces y on all paths of length k.
- pull C inv k y: the walk back from the leaves with an inverter. pull_inl: a returned
  root reproduces every leaf label. pull_inr: a returned pair is outside the range of C.
  pull_avoids: if y is not in the range of C* then pull returns an avoiding pair. Inverter
  hypotheses: inv z = some x implies C x = z; inv z = none implies z outside the range.
- calls_lt: at most 2^k - 1 inverter calls (calls mirrors pull's definition; bookkeeping).
- Ckt, eval, size: Boolean circuits as terms (wire, const, not, and, or, seq, both, tuple);
  constants and gates cost 1, wiring 0. range_small: for C on n = card iota bits given by
  a circuit cC, every labelling in the range of C* is computed from the k path bits by a
  circuit of size at most n + k (|cC| + 4 n).
- korten_core: if no circuit of that size computes y on the k path bits, then pull returns
  a pair z with Avoids C z.
- Small checks by `decide` on a toy map Bool -> Bool x Bool (pull finds the avoiding pair
  (true, true); returns the root on a labelling from the range; 3 calls at depth 2).
What it is and is not, plainly:
- It is the combinatorial core of Korten's proof sketch of Theorem 8 (K 934-1000) made
  exact; no new mathematics. Time, the oracle, Lemma 3 and the truth-table encoding are
  not modelled.
  The outcome matches what I wrote before starting (a few hundred lines, no new result).
- The circuit model is a term presentation. [by hand, NOT in Lean] every term is a DAG
  circuit with exactly `size` gates, and a straight-line program with s gates is a term of
  size s (add one gate at a time with both/seq). A reviewer should check this claim.
- The constant is mine (4 n per level for the selector, n for hardwiring x); Korten states
  O(|C| k). The circuits output all n bits of a leaf; Korten's truth table has log n more
  input bits and one output.
- korten_core's hypothesis `hard` is not shown to be satisfiable in Lean. By counting
  it is, when 2^k n is large against the bound (Korten's choice of k); not formalized.
  [per review] The count needs the term-to-DAG translation: Ckt itself is infinite
  (wire ranges over arbitrary index types), only the computed functions are finitely
  many. Reviewer's toy count: about 2^712 functions against 2^1024 labellings at k = 10.
- Not modelled: time, the NP oracle (only the abstract inverter), Lemma 3 (stretch n+1 to
  2n), Theorem 11's equivalence, anything about S_2 E.

## Limits
No proof in any paper was checked. Read at the level listed in the header only. Not read:
Vyas-Williams, Chen-Lu-Oliveira-Ren-Santhanam, Jerabek, Heller (all filed), Aaronson-
Wigderson, and the follow-ups named in J (Gajulapalli-Li-Volkovich, Chen-Li-Liang) beyond
their one-line descriptions. The two 2026 preprints are unrefereed; the second states
AI-found theorems and is treated as claimed. By-hand remarks are marked and are mine.
