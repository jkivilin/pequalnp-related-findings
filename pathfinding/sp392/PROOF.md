# SP392: gap-MCSP needs programs of length Omega(N log log N) over a fixed finite monoid

2026-12-21 15:19:07 UTC, Fable (AI model). A complete write-up of the argument sketched in NOTES.md Section 2,
after the first review. Second review (another AI model, Opus, adversarial, 2026-12-21):
found CORRECT, no mathematical error (and again by an independent nightly review, Fable,
2026-12-21/22, which corrected the prior-work statements in "Corollaries and scope" 3
and proposed the shorter proof in the Remark near the end); Step 2 checked against Cai-Lipton's own proof; the Opus review's
fixes are applied here (first version: PROOF-v1.md). Still a by-hand proof by an AI
model checked by an AI model: formalized in Lean afterwards (sp395); not refereed. Labels: [proved here] = argued in full below, by
hand; [cited] = a step of Barrington-Straubing used as stated (BS p. n = page n of
papers/superlinearbp.pdf, read as page images).

## Statement
Notation. n >= 1, N = 2^n. A truth table is a string X in {0,1}^N; C(X) is the least
number of gates of a circuit with AND, OR gates of fan-in 2 and NOT gates computing the
function with truth table X. A program over a finite monoid S, with input alphabet {0,1},
on N inputs is a sequence of instructions (i_1, f_1), ..., (i_R, f_R) with f_j : {0,1} -> S
and an accepting set Acc inside S; its value on X is f_1(X_(i_1)) ... f_R(X_(i_R)); its
length is R (BS p. 2).

THEOREM. Let S be a finite monoid, c > 2 a real number, and kappa = 1/(4 log2(3|S|)).
There is n_0 = n_0(S, c) such that for every n >= n_0, every program over S on N = 2^n
inputs of length at most kappa N log2 n has two truth tables X_v, X_u with
   C(X_v) <= n^c,   C(X_u) >= 2 n^c,
on which it takes the same value. In particular no such program accepts all X with
C(X) <= n^c and rejects all X with C(X) >= 2 n^c: the gap problem MCSP[n^c, 2n^c] has no
program of length kappa N log2 log2 N over S. (If NO instances are taken as C(X) > 2 n^c,
use G = 2 n^c + 1 in Step 5; the slack there covers it.)
The statement is ASYMPTOTIC ONLY, as in Barrington-Straubing: [per review, its numeric
check] n_0 is about 2^32 for |S| = 2 (that is N about 2^(2^32)), about 2^64 for |S| = 3..8,
about 2^512 for |S| = 5^5.

## Constants
[cited, BS p. 5] There are t >= 0 and q >= 1 with x^(t+q) = x^t for all x in S. Replace t by
max(t, 1); the identity still holds. [proved here] It then holds in the reversed monoid
S^R (powers of one element are the same in S and S^R) and, componentwise, in any direct
product of copies of S and S^R; and by induction on m, x^(t+mq) = x^t for all m >= 1.
Fix n and put
   k = kappa log2 n,
   l = floor((n^(c-1) - 1)/t),
   m = ceil(16 t n (c log2 n + 3)),
   r = 2t + mq.
For n large (c > 2): l >= 3n and l >= n^(c-1)/(2t).

## Step 1: few reads [cited, BS p. 11, with the count proved here]
The program has length at most N k. [proved here] Fewer than N/2 positions are read more
than 2k times (otherwise there are more than N k reads). So there is a set J of at least
N/2 positions each read at most 2k times; shrink J to exactly ceil(N/2) positions.
Fix every position outside J to 0. [cited, BS p. 11] The result is a program over S on the
inputs in J (a "restriction": the values emitted between reads of J are constants absorbed
into the instructions), and instructions emitting the identity may be added so that every
position of J is read exactly K = ceil(2k) times.

## Step 2: sweeps [cited: Cai-Lipton, SIAM J. Comput. 23(3) 563-572, pp. 569-571; BS p. 11, Lemma 4.1]
There is I inside J with |I| > |J|^(1/3^K) such that, with all positions of J outside I
fixed to 0, the sequence of reads of I splits into j <= K segments, each monotone
(increasing or decreasing) in one fixed linear order on I. That order is the order of
first reads, NOT numerical position: Cai-Lipton get it "by renaming the variables"
(cailipton.txt 361, 381, 411, 431). [per review, checked against Cai-Lipton's
proof; papers/cailipton.pdf; I read the passage at lines 425-434 of cailipton.txt] Their
order is built from blocks in which each variable's reads are consecutive, and "any block
can be collapsed to just one sequence"; their proof even gives |I| > |J|^(1/3^(K-1)).
[proved here] Collapsing is valid over any monoid: two consecutive instructions reading
the same position, (i, f), (i, f'), are one instruction (i, x -> f(x) f'(x)). After
collapsing, each segment reads each position of I at most once, in monotone order; a
position not read in a segment may be given an identity instruction there. What Step 3
uses is only this: within one segment, the instructions reading a set of positions of I
that are consecutive in that order are consecutive. Write I = {p_1, ..., p_L} in that
order, L = |I| > (N/2)^(1/3^K).

## Step 3: blocks with contents that depend on the pair [proved here; modifies BS Lemma 3.2]
Let L' = floor(L/l). For 1 <= a < b <= L' the segment Seg(a, b) is the set of positions
p_i with (a-1) l < i <= (b-1) l; it has (b-a) l >= l positions, and segments of a chain
a_0 < a_1 < ... are disjoint and consecutive. For every pair a < b fix a string
h_(a,b) in {0,1}^l (to be chosen in Step 5). (As placed here the content on Seg(a, b) sits
on its first l positions, which depend only on a; strings h_a indexed by a alone would
suffice. The pair notation is kept; nothing below changes.) The block of letter 1 on Seg(a, b) is: h_(a,b)
on its first l positions, 0 on the rest; the block of letter 0 is all zeros.
Colour the pair (a, b) by the tuple, over the j sweeps and the two letters, of the product
of the values the program emits in that sweep while reading Seg(a, b) holding the block of
that letter. In one sweep the instructions reading Seg(a, b) are consecutive, so this
product depends only on the block. There are at most |S|^(2j) <= |S|^(2K) colours.
[cited, BS p. 8, Lemma 3.1, proved there in six lines] If L' > r^(number of colours) there
is a chain a_0 < a_1 < ... < a_r with all pairs (a_(e-1), a_e) of one colour gamma.
For a word w = w_1 ... w_r over {0,1} let X(w) be the truth table that is 0 outside the
segments Seg(a_(e-1), a_e) and holds on the e-th segment the block of the letter w_e (with
content h_(a_(e-1), a_e) if w_e = 1). Define phi_s(letter) = the component of gamma for
sweep s and that letter. Then the value of the program on X(w) is
   s_0 Phi_1(w) s_1 Phi_2(w) ... Phi_j(w) s_j,
where s_0..s_j are fixed elements of S (products over the parts before a_0 and after a_r,
which hold zeros for every w), and Phi_s(w) = phi_s(w_1) ... phi_s(w_r) if sweep s runs
upward and phi_s(w_r) ... phi_s(w_1) if it runs downward. Reason: in sweep s the program
reads the chain's segments one after another (in order or in reverse), and on the e-th
segment it emits the product recorded by the colour, which is phi_s(w_e) because all CONSECUTIVE
pairs of the chain have colour gamma (the chain lemma gives exactly this). So Phi = (Phi_1..Phi_j) is a homomorphism from {0,1}* into
a product of copies of S and S^R, and the program's value on X(w) is determined by Phi(w).

## Step 4: two words with the same image [proved here]
Let u = 1^(t+mq) 0^t and v = 1^t 0^(t+mq), both of length r. With x = Phi(1), y = Phi(0) in
the product monoid: Phi(u) = x^(t+mq) y^t = x^t y^t = x^t y^(t+mq) = Phi(v), by the identity
of the Constants section. Hence the program takes the same value on X_u = X(u) and
X_v = X(v).
X_v has hard content on the first t segments of the chain, X_u on the first t + mq; they
agree on the first t.

## Step 5: X_v is simple, X_u is complex [proved here]
(a) X_v has at most t l ones. A function with at most W ones on n variables has a circuit
with n NOT gates, W (n-1) AND gates and W - 1 OR gates: C(X_v) <= t l n + n <= n^c by the
choice of l. This holds for every choice of the strings h.
(b) Choose all strings h_(a,b), a < b <= L', independently and uniformly. Fix a chain
a_0 < ... < a_r. The pairs (a_(e-1), a_e), e = 1..t+mq, are distinct, so X(u) for this
chain is an injective image of B = (t + mq) l independent uniform bits. The number of
circuits with at most G gates on n inputs is at most (3 (G+n)^2)^G <= 2^(G (2 log2(G+n) + 2)).
So Pr[C(X(u)) < 2 n^c] <= 2^(G (2 log2(G+n) + 2) - B) with G = 2 n^c. There are at most
L'^(r+1) <= 2^(n (r+1)) chains. If
   B > n (r+1) + 2 n^c (2 log2(2 n^c + n) + 2)                                   (*)
the union bound leaves a choice of all the strings h for which EVERY chain gives
C(X(u)) >= 2 n^c. Fix such a choice; it is made after I is known and before the colouring,
so whatever chain Step 3 produces, C(X_u) >= 2 n^c.
(c) Margin [per review]: the left side exceeds n(r+1) by about 12 n^c against roughly
7.2 n^c needed, so G = 2 n^c + 1 is covered too. (*) holds for large n: B - n (r+1) = mq (l - n) + t l - n (2t + 1) >= mq (l - n)
>= mq l / 2, using l >= 3n. And mq l / 2 >= m n^(c-1)/(4t) >= 4 n^c (c log2 n + 3)
> 4 n^c (c log2 n + log2 3 + 1) >= 2 n^c (2 log2(3 n^c) + 2) >= the last term of (*).

## Step 6: the chain exists [proved here: the arithmetic]
Needed in Step 3: L' > r^(|S|^(2K)). Now L' >= L/l - 1 > (N/2)^(1/3^K)/n^(c-1) - 1, K <= 2k + 1,
3^K <= 3 * 9^k = 3 n^(kappa log2 9), |S|^(2K) <= |S|^2 n^(4 kappa log2 |S|), and
log2 r = O(log n) (t, q, c fixed). Taking logarithms it suffices that
   (n - 1) / (3 n^(kappa log2 9)) > |S|^2 n^(4 kappa log2 |S|) O(log n) + (c - 1) log2 n + 1.
The left side is of order n^(1 - 2 kappa log2 3), the right of order
n^(4 kappa log2 |S|) log n, and 2 kappa log2 3 + 4 kappa log2 |S| < 4 kappa log2(3|S|) = 1.
So it holds for all large n.

## Conclusion
Steps 1-6: for n >= n_0 the program takes the same value on X_v (C <= n^c) and X_u
(C >= 2 n^c). QED. Cited ingredients: the Cai-Lipton lemma (Step 2), the chain lemma
(Step 3), the restriction bookkeeping (Step 1).

## Corollaries and scope
1. Bounded-width branching programs. [proved here from the theorem] An OBLIVIOUS, levelled
   program of width w (every node of a level reads the same position) is a program over
   the monoid of maps of a w-element set (BS p. 2), |S| <= w^w: length at least
   N log2 log2 N / (4 log2(3 w^w)) for MCSP[n^c, 2n^c]. [per review] For non-oblivious
   width-w programs, replace each level by at most w sublevels of width at most 2w: the
   length grows by a factor of about w and kappa is taken for (2w)^(2w).
2. Constant-depth formulas with AND, OR, MOD gates. The theorem holds for EVERY finite
   monoid, so all that is needed is a program of length at most the formula's size over a
   monoid depending only on the depth and the moduli (the standard construction; BS p. 14
   cite it). [checked later, sp394/TRANSLATION.md] Barrington-Therien (COINS TR 87-94, the
   report version of J. ACM 1988), proof of Thm 4, pp. 6-8: a depth-k levelled tree circuit
   becomes a string over a monoid M_k depending only on k, one letter per leaf plus two
   constant letters per gate, so length O(L) for L leaves (count by hand; the paper says
   "roughly preserving"). The MOD_q case (proof of Thm 5, p. 8) is a sketch with details
   omitted. Then such formulas for MCSP[n^c, 2n^c] have size
   Omega(N log log N), where size counts LEAVES (reads of inputs). It does NOT apply when
   bottom parity gates of unbounded fan-in are counted as single gates, which is the
   AC0-XOR measure in Pich's remark. So this is NOT the AC0-XOR circuit bound that would
   be nonlocalizable; it gives, for c > 2 and with the translation as checked above (MOD_q case resting on
   Barrington-Therien's sketch), the formula
   statement he said he believed.
3. Scope and novelty (rewritten 2026-12-21 21:29:00 UTC after the nightly review; [per review] unless
   marked). No prior proof of the statement for programs over monoids was found. Pich,
   "Localizability of the approximation method" (Comput. Complex. 33(2), art. 12, 2024,
   doi:10.1007/s00037-024-00257-0; arXiv 2212.09285) states this route as a belief. No
   work citing Barrington-Straubing was found applying it to MCSP.
   Prior lower bounds at the SAME small size parameter s = n^c, both in
   Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam (CHOPRS, ECCC TR19-168), both for one fixed constant c of theirs:
   - Thm 52 [statement and proof page read by me as an image, p. 39]: MCSP[n^c, n^(2c)]
     is not in AC0_d[O_1..O_d][poly(N)] when prod O_i <= N/(log N)^omega(1); the proof shows
     S = Omega(N^(log N)) gates, i.e. N^(Omega(log N)), superpolynomial. (An earlier version
     of this file said "Omega(N log N)": a misreading of the text layer.)
   - Thm 59 [statement read by me, T 2219-2222; SIZE_t at T 2192-2200]: for a universal
     constant c and all eps > 0, alpha > 2, MCSP[n^c, 2^((eps/alpha) n)] has no oracle
     formulas F with SIZE_3(F) <= N^(2-eps) and adaptivity o(log N / log log N) (at most
     that many oracles on any root-to-leaf path). SIZE_3 charges an oracle gate of fan-in
     beta a factor beta^2 on the size below it. [by hand] A formula for MCSP[n^c, 2n^c]
     also solves that wider gap, and an AND/OR formula has no oracles, so AND/OR formulas
     need N^(2-eps) leaves for that c. A constant-depth formula with MOD gates is covered
     as long as its size with every MOD gate of fan-in beta charged beta^2 stays below
     N^(2-eps) (adaptivity is at most the depth); for depth d and fan-in at most beta
     that is about leaves * beta^(2d) <= N^(2-eps).
   Other MCSP bounds: most sit at LARGE size parameters (2^Theta(n)):
   Cheraghchi-Kabanets-Lu-Myrisiotis (ICALP 2019); Cheraghchi, Hirahara, Myrisiotis,
   Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP" (STACS
   2021, LIPIcs 187, 23:1-23:19; Theory Comput. Syst. 68(4), 2024), with N^(1.5-o(1)) for
   nondeterministic, co-nondeterministic and parity branching programs, who state that
   they "fail to apply Neciporuk's method to MCSP"; Golovnev, Ilango, Impagliazzo,
   Kabanets, Kolokolova, Tal (ICALP 2019). At those parameters the theorem is subsumed.
   Exceptions: CHOPRS Thms 52 and 59 above (s = n^c), and Glinskih-Riazanov (LATIN 2022),
   N^(Omega(log log N)) for read-once nondeterministic branching programs at a linear
   size parameter (an incomparable model; abstract only, not read).
   Assessment: new, as far as found, for bounded-width (oblivious) programs over monoids containing a nontrivial group (for aperiodic S a program of length R is an AC0 circuit of size poly(R) and depth d(S) by Barrington-Therien, so CHOPRS Thm 52 already gives R >= N^(Omega(log N)) at their c) [per nightly review 2026-12-22], and for
   constant-depth formulas with MOD gates so wide that the product over levels of the maximum MOD fan-in exceeds about N/(log N)^omega(1) (roughly: fan-in above N^(1/d) for d MOD levels; narrower MOD gates are oracle gates within Thm 52's budget), at s = n^c.
   AND/OR formulas are covered at N^(2-eps) by CHOPRS Thm 59, and constant-depth AND/OR
   circuits at N^(Omega(log N)) by Thm 52 (including oracle gates, so MOD gates, whose fan-ins multiply over the levels to at most N/(log N)^omega(1)), both for their fixed c. Incremental: it is the
   Barrington-Straubing threshold lower bound transported to gap-MCSP (see the Remark
   below), as Pich suggested. (My first version misnamed the STACS 2021 authors.)
4. What it is not. Not a circuit lower bound (NOTES Section 4); not above any
   magnification threshold; no separation follows; not a nonlocalizable bound. The bound
   is n log log n in the input length, the same as BS's for thresholds; the method
   "do[es] not appear to generalize directly to give superpolynomial bounds" (BS p. 14).
5. Related documents, AI-produced and unrefereed, recorded as CLAIMED and not used [per
   review]: Thistlethwaite, Zenodo 25138478 (2026-12-06), a (2 + small constant) N gate
   bound for sparse and gap MCSP over the full binary basis, a different model; Matsuo,
   Zenodo 23234961 (2026-10-08), "An Audit of Nonlocal Approaches to General Shared-DAG
   Lower Bounds for Gap-MCSP" (papers/matsuo-audit-2026.pdf): I skimmed its first page and
   searched its text: no mention of Barrington-Straubing or bounded width; one sentence
   pointing to existing formula and branching-program bounds.

## Remark: a shorter proof, valid for every c > 1 (added 2026-12-21 21:29:00 UTC)
The idea is the nightly reviewer's; the details below are [proved here] by me and have
been checked by one Opus review (2026-12-21; its fixes applied) and formalized in Lean (sp395: gapMCSP_program_general, gapMCSP_program_lower_bound_of_one_lt, no_program_decides_MCSP). It shows the theorem is the Barrington-Straubing
threshold bound transported through a random-subset embedding, and it removes the
random block contents, the union bound over chains, and the condition c > 2.
THEOREM'. Let S, kappa be as in the theorem and c > 1 real. For all large n, every
program over S of length at most kappa N log2 n takes the same value on some X_v with
C(X_v) <= n^c and some X_u with C(X_u) >= 2 n^c.
Proof. Step 1 as above gives J, |J| = ceil(N/2). Put G = 2 n^c and
W = ceil(5 n^c (c log2 n + 3)).
(R) There is R inside J with |R| >= |J|/4 such that every truth table X whose ones all
    lie in R and which has at least W ones satisfies C(X) >= G.
    Proof of (R): put each position of J into R independently with probability 1/2. A
    function f with C(f) < G and at least W ones has all its ones inside R with
    probability at most 2^(-W) (0 if it has a one outside J). The union bound is over
    FUNCTIONS f of complexity below G, not over tables supported in R: there are at
    most (G+1) (3 (G+n)^2)^G <= 2^(4 n^c (c log2 n + 3) + log2(G+1)) of them (Step 5(c)
    arithmetic), and W exceeds that exponent by more than 2 for large n. So with
    probability above 3/4 no such f has its ones inside R; then any X supported in R
    with at least W ones is not the table of a function of complexity below G. And
    |R| >= |J|/4 fails with probability about e^(-N/32) (Chernoff), far below 1/4. The
    union bound above is below 1/4, so the total failure probability is below 1/2. R
    may depend on the program; only its existence is used. The margin in W also covers
    the NO side read as C > 2 n^c (G = 2 n^c + 1).
Fix the positions of J outside R to 0 and apply Step 2 to R in place of J: I inside R,
L = |I| > |R|^(1/3^K) >= (N/8)^(1/3^K). Apply Step 3 with l = 1 and the constant content
h = 1: the block of letter 1 on a segment is a single one on its first position, the
block of letter 0 is all zeros (Step 3 holds for any fixed contents). Take m = ceil(W/q),
r = 2t + mq; Step 4 is unchanged. Then X_v has exactly t ones, so
C(X_v) <= t n + n <= n^c for large n (this is where c > 1 is used); X_u has t + mq >= W
ones, all in I inside R, so C(X_u) >= 2 n^c by (R). Step 6: L' = L, log2 r = O(log n)
still, and N/2 becomes N/8; the same inequality holds for large n. QED.
The same argument gives MCSP[n^c, n^(c')] for any constants c' >= c > 1: take
G = n^(c') + 1 and W = ceil(5 n^(c') (c' log2 n + 3)); log2 r stays O(log n). For c' = c
this is exact MCSP at threshold n^c. [by hand]

## Checklist for the reviewer
- Step 2: checked by the second review against Cai-Lipton's proof (block collapse).
- Step 3: the product over a segment depends only on its block (uses that a sweep reads
  the segment's positions consecutively), and that prefix/suffix parts are the same for
  all w.
- Step 5(b): order of choices is program -> I -> all strings h -> colouring -> chain; the
  union bound is over all chains, so the chain may depend on h.
- Step 5(c) and Step 6 arithmetic; the role of c > 2 (l >= 3n) and of kappa.
- The complexity measure: gates of fan-in 2 over AND/OR/NOT; other standard measures
  change constants only [by hand, not checked case by case].
