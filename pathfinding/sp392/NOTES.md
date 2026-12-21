# SP392: Pich's candidate for a nonlocalizable lower bound

2026-12-21 15:08:17 UTC, Fable (AI model). These are the working notes from BEFORE the proof; the result and
its review status are in PROOF.md and DONE.md (reviewed, found correct). Outcome of the
notes in one line: the structure of the
Barrington-Straubing argument is written down from the paper; I give a SKETCH, not a proof,
that it applies to gap-MCSP for formulas and bounded-width programs; the step from
formulas to circuits fails at a place I can name; nothing is proved. The interim version
(before the paper arrived) is NOTES-interim.md; its Section 3 is repeated here as Section 3.
Labels: [cited] = read in the paper (BS p. n = page n of papers/superlinearbp.pdf, read as
page images); [by hand] = mine, unchecked; [sketch] = an argument outline, not a proof.

## 0. The candidate [cited]
P2 272-280 (Pich): "I believe that Barrington-Straubing lower bound for Omega(n log log n)-
size formulas of constant-depth with parity gates can be used to show the hardness of
MCSP[n^c, 2n^c] for Omega(n log log n)-size formulas of constant-depth with parity gates at
the bottom. Since MCSP[n^c, 2n^c] is computable by AC0-XOR[O(N)] with local oracles, if we
could make the lower bound work for circuits instead of formulas, it would give us an
example of a concrete nonlocalizable lower bound."

## 1. The Barrington-Straubing argument [cited]
Model (BS p. 2): a program over a finite monoid N with input alphabet A is a sequence of
instructions (i_1, f_1), ..., (i_r, f_r), f_j : A -> N; on input a_1...a_n it emits the
product f_1(a_(i_1)) ... f_r(a_(i_r)) and accepts if that lies in a set X. Bounded-width
branching programs of length r are programs of length r over a monoid of maps, and
conversely (width |N|).
Results (BS p. 3-5), all with length Omega(n log log n): Theorem 1.1, MOD p over a monoid
whose groups have order dividing q, p not dividing q; 1.2, AND over a group (Cai-Lipton);
1.3, every nonconstant threshold function, for bounded-width programs; 1.4, the word
problem of a nonsolvable group over a monoid with solvable groups; 1.5, "Any family of
ACC0 formulas recognizing L_G, where G is a nonsolvable finite group, has size
Omega(n log log n)", where an ACC0 formula is an ACC0 circuit that is a tree and "the size
of such a formula is the number of nodes".
The one theorem behind all of them (BS p. 6, Theorem 2.2): M, N finite monoids with M not
in rcl(N) (the monoids dividing a power of N x N-reversed); psi : A* -> M a surjective
homomorphism with psi(a) = 1 for some letter a; programs over N of length n k(n) with
n^(1 / (3|N|)^(2 |A| k(n))) -> infinity; m_1, m_2 "N-separated by psi". Then for large n
there are w, w' in A^n with psi(w) = m_1, psi(w') = m_2 on which the program gives the
same value.
Structure of the proof:
 (i) BS p. 11: at least n/2 positions are read at most 2 k(n) times; fix the others to the
     letter a.
 (ii) BS p. 11, Lemma 4.1 (Cai-Lipton): a set I of more than n^(1/3^k) positions on which
     the reading order splits into at most k monotone runs; fixing the rest makes the
     program "k-sweeping" on I.
 (iii) BS p. 8, Lemma 3.1 (a generalization of Erdos-Szekeres): any k-colouring of pairs
     i < j from 1..n with n > r^k has a chain i_0 < ... < i_r with all (i_t, i_(t+1)) of one
     colour. Applied (Lemma 3.2, BS p. 8-9) to the colouring of a segment by the values the
     program emits when the segment holds a padded letter alpha_(j-i)(b): on inputs of the
     form u alpha(b_1) ... alpha(b_r) v the program's value is s_0 phi_1(w) s_1 ...
     phi_k(w) s_k for a homomorphism Phi = (phi_1..phi_k) into a product of copies of N
     and its reversal. "The foregoing lemma allows us, in a sense, to view programs as
     homomorphisms." The maps alpha_i : A -> A^i are ARBITRARY in Lemma 3.2 ("for each
     i > 0 a map alpha_i"); Proposition 3.4 takes alpha_i(b) = b a^(i-1).
 (iv) BS p. 9, Lemma 3.3: two words u, v of the same constant length r with psi(u) = m_1,
     psi(v) = m_2 and Phi(u) = Phi(v); this is where M not in rcl(N) is used.
The property of the hard function that is used: it separates two classes of a
homomorphism psi onto a monoid M outside rcl(N); in other words it is (contains) a regular
language whose algebra the program's monoid cannot simulate. For thresholds (Lemma 5.1,
BS p. 13) the only fact used about N is an identity m^(t+q) = m^t for all its elements.
Where log log n comes from (BS p. 12): the hypothesis needs (3|N|)^(2|A|k(n)) = o(log n),
i.e. k(n) <= c log log n with c = 1/(4 |A| log(3|N|)). Two exponentials: the Cai-Lipton
set has size n^(1/3^(2k)), and the chain lemma needs r^(|N|^(|A| j)) < that. "The
combinatorial methods used here do not appear to generalize directly to give
superpolynomial bounds" (BS p. 14).
Formulas (BS p. 14, proof of 1.5): "The constructions of [5] and [15] associate to an ACC0
formula a program over a solvable group whose length is equal to the size of the formula."
[per review] "over a solvable group" cannot be literal (their own Theorem 1.2 rules out
linear-length group programs for AND); read: a monoid whose groups are solvable. Also a
slip in the paper: the proof of Theorem 2.2 cites "Lemma 2.1" where Lemma 4.1 is meant.

## 2. Does MCSP have the property? [sketch, by hand; NOT a proof]
Not literally: gap-MCSP is not a union of classes of a homomorphism onto a finite monoid.
But the proof needs less than the theorem states. What steps (i)-(iii) give, for ANY
choice of the maps alpha_i, is: on inputs built from r padded blocks on the set I, the
program computes a homomorphic image of the word of block letters. So it suffices to have
(P) two words u, v over {0,1} of equal length r with Phi(u) = Phi(v) for every
    homomorphism Phi into monoids of the given kind, and block maps alpha_i, such that
    the input built from v is a YES instance and the input built from u is a NO instance
    (u carries more hard blocks).
Candidate for (P), following the threshold case: every finite monoid satisfies
x^(t+q) = x^t for some t, q; so u = 1^(t+mq) 0^t and v = 1^t 0^(t+mq) have Phi(u) = Phi(v)
for every m >= 1 (x^(t+mq) y^t = x^t y^t = x^t y^(t+mq)). Take alpha_i(0) = 0^i and
alpha_i(1) = a block carrying l fixed "hard" bits followed by zeros (restricting the chain
lemma to a grid so that every block has room), all other positions 0. Then the input from
u has t + mq hard blocks and the input from v has t, and the first t blocks are the same.
- Upper bound for v: its truth table has at most t l ones, so circuit size O(t l n)
  (one term per 1).
- Lower bound for u: the map from block contents to truth tables is injective, so for
  most contents the truth table needs circuits of size about (t + mq) l / O(n) (counting).
- With m about n^2 times a constant the ratio exceeds 2; r = 2t + mq is then polylog(N),
  which the chain lemma still affords since r^((log N)^(c')) < N for small c'.
So, IF this goes through, gap-MCSP[s, 2s] with s polynomial in n needs programs of length
Omega(N log log N) over any fixed finite monoid: in particular bounded-width branching
programs, and ACC0 formulas in the sense of BS Theorem 1.5, which include constant-depth
formulas with parity gates. For c > 2 and assuming the cited formula-to-program translation, that is Pich's belief, in a wider form. It is essentially the
threshold theorem (BS 1.3) transported: gap-MCSP on these inputs is a threshold function
of the number of hard blocks.
What a proof still needs, and where I see risk:
 a. redo step (i)-(ii) with the fixed letter 0 and the blocks living on the scattered set
    I, not on an interval: the truth table then has its hard bits at positions chosen by
    the adversary; the upper bound for v survives (it only counts ones), the counting
    lower bound for u survives (injectivity), but both must be rechecked with I in place;
 b. the block-length control ("restrict to a grid") inside Lemma 3.1 and its cost;
 c. the exact parameters s and the gap 2, and whether YES/NO come out the right way round
    for the version MCSP[n^c, 2n^c] that Pich names;
 d. growth of r with n in Lemma 3.3 / 3.2, which the paper only uses for constant r.
None of a-d is done here.

## 3. Locality: the logic, one way at a time [by hand, from P2 and T; unchanged]
 (U) [as Pich states it; the nearest statement I have read is T's A1_O for MKtP at size
     N^1.01] MCSP[n^c, 2n^c] has AC0-XOR circuits of size O(N) with local oracle gates.
 a. A CIRCUIT bound Omega(N log log N) for that problem in AC0-XOR, together with (U),
    would imply that the argument proving it does not extend to circuits with those
    oracle gates. That is all "nonlocalizable" means here.
 b. It would imply no separation: the frontier's threshold is AC0-XOR size N^1.01
    (T 162-163), above N log log N.
 c. The FORMULA bound alone says nothing about locality unless there is an oracle formula
    upper bound below N log log N; unfolding (U) into a formula repeats its shared XOR
    gates.
 d. [by hand; reworded after review] This route shows tolerance to oracle gates only for
    small fan-in f: an oracle gate is absorbed into a larger monoid, and since the constant
    is about 1/log|S|, roughly 2^f f = o(log log N) is what it can afford. For larger f it
    shows nothing either way.

## 4. Formula to circuit: where it breaks [cited + by hand]
The break is at the one sentence that brings in formulas (BS p. 14): the translation
gives "a program ... whose length is equal to the size of the formula". Program length
counts every READ of an input along the whole computation; step (i) of the proof needs
most inputs to be read at most 2 k(n) = O(log log n) times. A formula of size S makes S
reads in total. A circuit of size S, unfolded into a formula, makes up to S^(depth) reads,
because a shared gate is re-read once per path; so a circuit of size O(N) is not a
program of length O(N), and the theorem says nothing about it. To cross, one would need
a version of the sweeping/Ramsey argument for DAGs, where an input read once feeds many
paths; I know of none, and the paper's own outlook is about polynomial length, not about
circuits. A second mechanism [per review]: AC0-XOR[O(N)] counts GATES, and bottom XOR
gates of unbounded fan-in let O(N) gates make about N^2 input reads even without any
sharing, while BS's formula size counts the nodes of a tree. This is also why (3c) and Pich's "if we could make the lower bound work for
circuits instead of formulas" point at the same gap.

## 5. Plain summary
- Item 1: done from the paper.
- Item 2: a sketch that the method reaches gap-MCSP for formulas and bounded-width
  programs, via counting hard blocks; plausible, unproved, four named gaps.
- Item 3: the logic is settled (3a-3c); tolerance to oracle gates only for constant
  fan-in, by a rough argument.
- Item 4: the formula-to-circuit step fails because the method charges for input reads,
  and circuits share.
- Nothing here is a nonlocalizable circuit lower bound, and nothing reaches a separation.
A self-contained lemma worth Lean later, if the sketch is ever completed: the word
identity x^(t+mq) y^t = x^t y^(t+mq) in a finite monoid with x^(t+q) = x^t for all x, and
the chain lemma (BS Lemma 3.1).

## 6. The published version (2026-12-21 15:09:01 UTC)
The user then also supplied the journal article itself (papers/bs-jcss1995.pdf). I compared
its pages 375-376 with the preprint: Theorems 1.1-1.5, the program model and the sentence
defining an ACC0 formula and its size are the same. The proofs (journal pages 377-381)
were not compared; the "BS p. n" citations above remain to the preprint.

## 7. After the first review (2026-12-21 15:19:35 UTC)
The reviewer verified the paper facts above against the page images. Its main point: the
sketch of Section 2 is subsumed by known bounds at large size parameters but not, as far as
it found, at s = n^c; and my lower bound for the complex instance was unjustified with
fixed block contents. With contents depending on the pair of positions and a union bound
over chains the argument can be completed; the full write-up is PROOF.md. Gaps c and d of
Section 2 are moot there (the orientation is fixed: the instance with MORE hard blocks is
the NO instance; Lemma 3.3 is not used). Status of PROOF.md: by hand; since reviewed twice and
found correct (see its header).
