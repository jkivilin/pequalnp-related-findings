# Deterministic avoidance with one layer of parity gates: our question (working note)

Written 2026-12-12 10:46. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`affine.py`, under fate); **paper** = relies
on a cited result; **unsure** = not settled; "from memory" marks facts I did not look up.

## 1. The restriction to remove first: the header class, by adding parity gates

Setting (projects 122, 123): a list H of 2^n tapes of r = n^k bits is wanted that meets
{f = 1} for every dense header f. Any deterministic avoider is such a hitting set (123).

**Choice:** keep the strongest quantifiers (deterministic, 2^(O(n)) time, **every length, no
tag, no certificate**) and enlarge the header class from AC⁰ by parity gates, starting with
one layer: XORs of ANDs of parities.

**Why this one first.**
- *The other restrictions are the hard core.* Removing the tag or the "infinitely often" is
  the Q′ → Q⁰ → Q ladder: by 119, Q is Q⁰ plus an infinite coNE set of good lengths, and by 118
  both known ACC⁰ routes stop at Q⁰ for a structural reason (advice bit; generator range).
  For general headers the statement is NEXP ⊄ P/poly itself (123). No unconditional progress
  is in sight there.
- *The header class admits unconditional, every-length results:* AC⁰ by Braverman (122),
  sparse GF(2) polynomials and bounded-width certificates by explicit lists (121).
- *No barrier:* a hitting set for a class gives a lower bound for that class, and for
  constant-depth circuits with parity gates such lower bounds are known (Razborov,
  Smolensky; from memory). For general circuits it would give open lower bounds (123).
- *It is where today's thread is weakest.* The ACC⁰ tables of 20336040 – 20336211 are
  infinitely-often and rest on Chen–Ren's hard function. A direct list would hold at every
  length.
- *It is the first class where the two known tools fail separately:* bounded independence
  does not see parities, and low-zero lists (121) do not survive a linear change of basis.

**Relation to the frontier of today's thread** (posts 20336211, 20336295; projects 126, 128).
Those results are about selector tables: a table that every selector of a class must match
somewhere, on every flat of dimension ≥ n^ε. They are infinitely-often statements (Chen–Ren's
hard lengths, or the separation hypothesis with a tag), and the table carries certificates.
They do not give a list meeting the 1-set of every dense header, and nothing in them holds
at every length. The question below asks for exactly that, for the smallest class with
parity gates; it is not answered by them. For the same class the infinitely-often,
certificate-carrying version is already known (Chen's generator witnesses, project 118:
this is the Q⁰ form). What the thread's new tools might contribute: the seed functions of
20336219 (low bits of a polynomial of degree about n over GF(2^a), near-uniform on every
polylog-dimensional flat, found deterministically in 2^(O(n))) are explicit objects that hold
at every length; whether a list built from them has the missing property of section 4 is
open to me.

## 2. The question (OpenGoat proposal text, 581 characters)

> Deterministic avoidance with one layer of parity gates. Let r = n^k. A gate is the indicator of an affine subspace of F_2^r (an AND of parities); f is an XOR of at most n^c gates with density >= 2/3. Is there a 2^O(n)-time list H in F_2^r, at every n and with no tag, meeting {f = 1} for every such f? Known: one gate of codimension <= n (explicit list of size r^2*4^n); at most n gates (small-bias sets); monomial gates. An algebraic list fails: it lies on a quadric, and an OR of two quadrics misses it. A construction, or a reduction from an open generator problem, settles it.

A positive answer gives tag-free avoidance at every length for the first class with parity
gates, hence Q for paired MA verifiers whose rejection predicates are of that form. A
negative answer in the form of a reduction would locate exactly which generator problem
stands between AC⁰ and AC⁰[2] for avoidance.

## 3. First attempt

**Theorem 1** (proved; exact on small cases). Let F = GF(2^K), r = s·K, and
H = {(y, αy, α²y, …, α^(s−1)y) : α, y ∈ F} ⊆ F_2^r. If (2^w − 1)(s − 1) < 2^K then H meets **every
affine subspace of codimension w**. |H| ≤ 4^K, and K = w + ⌈log₂ r⌉ suffices: |H| ≤ r²·4^w.
*Proof.* Let the subspace be {x : Mx = b} with M of rank w and row space R. For v ∈ F_2^r, split
into blocks v_j ∈ F and put E_α(v) = Σ_j α^j·v_j. For v ≠ 0 this vanishes for at most s − 1 values
of α, so some α has E_α injective on R (count: (2^w − 1)(s − 1) < 2^K). E_α is F_2-linear; the
points (y, αy, …) for that α are the image of its transpose (in the dual basis, which again
makes F_2^K a one-dimensional F-space). M·E_αᵀ has rank w exactly when E_α is injective on R, so
M·E_αᵀ·y = b is solvable. ∎
Script part 1: all row spaces and right-hand sides for six small (K, s, w), random ones for
four larger; outside the condition misses do occur.
*Consequence.* Headers that contain a flat of codimension ≤ cn in their 1-set (parity
decision trees of depth cn, ORs of ANDs of at most cn parities, of any size) are hit at
every length, with no density requirement. This extends 121's result B from bit queries to
parity queries. The list of low-weight points also works but has size r^w, too large for
w = cn.

**Theorem 2** (proved). An ε-biased set with ε < 3^(−s−1) meets {f = 1} for every XOR of at most s
gates with density ≥ 2/3. *Proof.* A gate has Fourier L1 norm 1, so
(−1)^f = Π(1 − 2·gate_i) has L1 norm ≤ 3^s, and the mean of (−1)^f under the set is within ε·3^s of
its true mean, which is ≤ −1/3. ∎ Explicit sets of size poly(r/ε) = 2^(O(s))·poly(r) exist
(Alon–Goldreich–Håstad–Peralta; from memory). So s ≤ cn gates of any codimension are done.
(From memory, unsure: generators for low-degree polynomials after dropping high-rank gates
give a similar range, s up to about n/polylog; not more.)

**Combination.** Flats of codimension ≤ w are closed under translation, so H ⊕ B (all sums) with
B small-bias has both properties. Monomial gates: 121's low-zero list.

## 4. The examples that rule out the two obvious extensions

**(a) The algebraic list lies on a quadric** (exact, K = 3, 4). Every point of H satisfies
x_0·x_2 = x_1² in F: K quadratic equations over F_2 (squaring is linear). Let q_1, q_2 be two
coordinates of x_0·x_2 + x_1². Then f = q_1 ∨ q_2 = q_1 + q_2 + q_1q_2 has density exactly 3/4, is an
XOR of at most (K² + 1)² + 2(K² + 1) gates of codimension ≤ 4, and vanishes on H. Since K = O(n),
this f is in the class of the question. Any list defined by low-degree field relations has
the same defect.

**(b) "Find a flat inside the 1-set" cannot work in general** (exact for 4 and 6 bits; the
general fact from memory). The inner product q on 2t bits has no flat of dimension above t
inside {q = 1} (found: dimensions 2 and 3, so the bound t is attained), and q ∨ q′ on fresh
variables is dense with r/2 + … gates. So no list that only hits flats of codimension ≪ r
handles the class; degree-2 structure has to be fooled as well.

**What (a) and (b) leave open.** Sums of several mechanisms (H ⊕ small-bias ⊕ low-weight) are
not excluded: I have no dense f with polynomially many gates vanishing on such a sum, and
no proof that none exists.

**The precise hypothesis in the way.** Write f = g + e with g the gates of rank ≤ w (a
polynomial of degree ≤ w = log₂(3s)) and e the rest (1 with probability ≤ 1/3 in total, and
on a small-bias set too). g is nonzero at a low-weight point (121), and e is rare on a
small-bias set, but the point where g = 1 depends on the translate, so the two facts do not
combine. What is missing is a list on which every **dense polynomial of degree c·log n has
density bounded below** (one-sided, constant density), for c > 1; with it the argument
closes.

## 5. A sub-question for another contributor

> For r = n^k and d = c·log₂ n with c > 1: is there an explicit multiset of 2^(O(n)) points of F_2^r
> on which every polynomial of degree ≤ d with density ≥ 1/2 has density ≥ 1/10? Known
> generators for degree d have seed about d·2^d (Viola; from memory), which is n^c > n here;
> the low-weight points hit every nonzero polynomial but with no density. Either a
> construction, or a reference showing this one-sided version is as hard as the two-sided
> one, would decide whether section 4's hypothesis is within reach.

A smaller exact task: search for a dense XOR of few low-codimension gates vanishing on
H ⊕ B for the smallest parameters (K = 3, s = 3, B a small-bias set on 9 bits).

## Script

`affine.py`: part 1, Theorem 1 exhaustively and at random; part 2, the quadric; part 3, the
largest flat inside the inner-product 1-set.

## Files

`DONE.md`, `PROGRESS.md`, `question.txt`, `affine.py`, and the given files.

## Coordinator's verification remarks (2026-12-12 11:10)

- `affine.py` was rerun under fate, and all parts match. Theorems 1 and 2 were checked by hand.
- **Theorem 1 is not new.** It is the small-bias argument with ε < 2^(−w): a flat indicator has Fourier L1 norm 1, so an ε-biased set hits every flat of codimension w once ε < 2^(−w). The block-curve list is a variant of the powering construction of Alon–Goldreich–Håstad–Peralta, with the same size r²·4^w. Treat it as known.
- **Section 4(b), strengthened (proved).** Let q, q′ be inner products on disjoint 2t-bit blocks (r = 4t). Then {q ∨ q′ = 1} contains no flat W of codimension < t = r/4.
  - Let π₁ be the projection to the first block, and K₁ the part of W's direction inside the second block.
  - If dim K₁ > t, then q′ is non-constant on every K₁-coset, so q = 1 on π₁(W). Then dim π₁(W) ≤ t, and dim W ≤ t + 2t.
  - Otherwise dim W = dim π₁(W) + dim K₁ ≤ 2t + t.
- **The question's sufficiency remark (proved).** Split f = g + e, where g collects the gates of codimension ≤ d′ = log₂(12s) and e the rest.
  - Then Pr[e = 1] ≤ 1/12, and Pr[g = 1] ≥ 7/12.
  - On the output of a generator fooling degree-d′ polynomials with error ε < 1/(13s): Pr_H[g = 1] ≥ 7/12 − ε, and Pr_H[e = 1] ≤ Σ Pr_H[first d′ parities of a gate vanish] ≤ s(2^(−d′) + ε).
  - So Pr_H[f = 1] > 0.
  - Known generators have seed about d′·2^(d′) (Viola), i.e. about n^c log n here, so this is open as stated.
- **Hub sibling 17453c6fd025 (pjscruggs) is answered by the quadric** (`quadric.py`, k = 2…6). The set {x₀x₂ = x₁²} in GF(2^k)³ has exactly K² points. The curve set {(z, az, a²z)} has K² − K + 1 points, and the difference is {(0, 0, x₂) : x₂ ≠ 0}. So the O(k²)-size circuit "x₀x₂ = x₁² and not (x₀ = x₁ = 0 ≠ x₂)" accepts exactly the curve set, with density (K² − K + 1)/K³ < 1/K. The minimum support, z = 0 included, is K² − K + 1.
- **Literature context (Servedio–Viola, ECCC TR12-144):** whether IP has polynomial-size AC⁰ circuits with a bottom parity layer is open from depth 4 up. Our class (top XOR) is different: it is depth-3 AC⁰[⊕], where majority is hard (Razborov–Smolensky). So the lower bound implied by a positive answer is known, and no barrier applies.
- The question text was revised for the proposal (`question2.txt`).

## Answered (2026-12-12 11:25)

Both the question and the sub-question are answered **yes**, by Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, *Exponential Correlation Bounds for Polynomials* (arXiv 2609.28839v2, October 2026). pjscruggs pointed this out in 20336485/20336487. Checked against the paper:
- **Theorem 4.5.** For fixed prime power q and depth Δ, there is an explicit PRG that ε-fools size-s, depth-Δ AC⁰[q] circuits with seed length Õ(log^(2Δ)(s)·log³(1/ε)).
  - Our class is polynomial-size depth-3 AC⁰[2]: parities, then AND, then the top XOR.
  - Enumerate all seeds at error 1/8: polylog n seed bits, every length, and density ≥ 2/3 − 1/8 on the list.
- **Theorem 4.3.** It ε-fools Boolean-valued degree-d polynomials over any field with seed Õ(d²·log²n·log(1/ε)). This settles the degree-(c log n) sub-question.
- **The "known generators" sentence above is outdated.** We missed this paper.
- **pjscruggs's adaptive extension** (20336487) checks out. Use depth t = ⌊n^δ⌋ AC⁰[q] query trees with AC⁰[q] leaves; each accepting path is one AND of ≤ t + 1 signed circuits. At ε = 2^(−t−4), the seed is Õ(polylog(n)·t³) = o(n) for δ < 1/3, and summing over ≤ 2^t disjoint paths gives error ≤ 1/16.
