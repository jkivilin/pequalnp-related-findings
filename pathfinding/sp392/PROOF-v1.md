Superseded by PROOF.md. The STACS 2021 authors named below are Cheraghchi-Hirahara-Myrisiotis-Yoshida.

# SP392: gap-MCSP needs programs of length Omega(N log log N) over a fixed finite monoid

2026-12-21 15:19:07 UTC, Fable (AI model). A complete write-up of the argument sketched in NOTES.md Section 2,
after the first review. NOT yet reviewed in this form; a second review is required before
anything is said outside this folder. Labels: [proved here] = argued in full below, by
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
program of length kappa N log2 log2 N over S.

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

## Step 2: sweeps [cited, BS p. 11: Lemma 4.1 (Cai-Lipton) and the sentence after it]
There is I inside J with |I| > |J|^(1/3^K) such that the restriction to I (all positions of
J outside I fixed, here to 0) is a j-sweeping program with j <= K: its instructions split
into j segments, each reading the positions of I once, in increasing or in decreasing
order (definition: BS p. 7). I use this exactly as BS state it; I did not re-derive that
the restriction is sweeping, nor read Cai-Lipton's proof. THIS IS THE ONE STEP TAKEN ON
TRUST. Write I = {p_1 < ... < p_L}, L = |I| > (N/2)^(1/3^K).

## Step 3: blocks with contents that depend on the pair [proved here; modifies BS Lemma 3.2]
Let L' = floor(L/l). For 1 <= a < b <= L' the segment Seg(a, b) is the set of positions
p_i with (a-1) l < i <= (b-1) l; it has (b-a) l >= l positions, and segments of a chain
a_0 < a_1 < ... are disjoint and consecutive. For every pair a < b fix a string
h_(a,b) in {0,1}^l (to be chosen in Step 5). The block of letter 1 on Seg(a, b) is: h_(a,b)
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
segment it emits the product recorded by the colour, which is phi_s(w_e) because all pairs
of the chain have colour gamma. So Phi = (Phi_1..Phi_j) is a homomorphism from {0,1}* into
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
(c) (*) holds for large n: B - n (r+1) = mq (l - n) + t l - n (2t + 1) >= mq (l - n)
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
(C >= 2 n^c). QED, subject to Step 2 as cited.

## Corollaries and scope
1. [proved here from the theorem] Bounded-width branching programs: a program of width w
   is a program over the monoid of maps of a w-element set (BS p. 2), |S| <= w^w; so width-w
   programs for MCSP[n^c, 2n^c] need length at least N log2 log2 N / (4 log2(3 w^w)).
2. [cited step, not checked] ACC0 formulas: BS p. 14 say an ACC0 formula becomes a program
   "whose length is equal to the size of the formula" (size = number of nodes); they write
   "over a solvable group", which cannot be literal (by their own Theorem 1.2 group
   programs of linear length cannot compute AND); it must mean a monoid all of whose
   groups are solvable, of size depending on the depth and the moduli. IF that
   translation holds with a monoid depending only on the formula's depth and moduli,
   then constant-depth formulas with AND, OR and MOD gates for MCSP[n^c, 2n^c] need
   Omega(N log log N) nodes. I have not read the cited constructions.
3. Scope [per review, with its citations; not re-read by me]. The strong known lower
   bounds for MCSP are at LARGE size parameters: Cheraghchi-Kabanets-Lu-Myrisiotis
   (N^(3-o(1)) De Morgan formulas, N^2/2^(O(sqrt(log N))) for formulas over the full basis
   and branching programs) at parameter about 2^n/n; Oliveira-Pich-Santhanam Theorem 2 at
   [2^((1-delta)n), 2^(n-1)]; Chen-Huang-Myrisiotis-Yang-like results (STACS 2021) also
   at large parameters. At those parameters the theorem above is subsumed. It is stated
   for the small parameters s = n^c, c > 2, where the reviewer's (non-exhaustive) search
   found nothing stronger. Whether it is new there is NOT established.
4. What it is not. Not a circuit lower bound (NOTES Section 4); not above any
   magnification threshold that I know of for programs or formulas; no separation follows.
   The bound is n log log n in the input length, the same as BS's for thresholds; the
   method "do[es] not appear to generalize directly to give superpolynomial bounds"
   (BS p. 14).

## Checklist for the reviewer
- Step 2 is cited, not re-proved: in particular that after Cai-Lipton's lemma every
  restriction to I is sweeping in the sense of BS p. 7 (each segment reads ALL of I once).
- Step 3: the product over a segment depends only on its block (uses that a sweep reads
  the segment's positions consecutively), and that prefix/suffix parts are the same for
  all w.
- Step 5(b): order of choices is program -> I -> all strings h -> colouring -> chain; the
  union bound is over all chains, so the chain may depend on h.
- Step 5(c) and Step 6 arithmetic; the role of c > 2 (l >= 3n) and of kappa.
- The complexity measure: gates of fan-in 2 over AND/OR/NOT; other standard measures
  change constants only [by hand, not checked case by case].
