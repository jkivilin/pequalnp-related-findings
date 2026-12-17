# 343: Fable review of the executor's three texts (2026-12-17 10:55Z)

Read: the three texts, DONE.md, lean/RootSep.lean (statement only), card files as saved by the executor, and the
three threads again at 10:55Z. In the papers (text extractions in papers/): Lee-Viola TR25-071 abstract,
Definition 3, Theorem 10, Corollary 11, Section 1.2, Theorem 26 with its proof, Lemmas 27-29, Theorem 30,
Claims 33, 35, 37, Lemma 34 with proof, the start of the Lemma 29 proof, Section 8.2 with Claim 42;
Forbes-Kelley Corollary 4.3; Chen-Tal-Wang Theorem 1.2 and Lemma 4.1; Tamaki Theorem 1.1.
NOT read: Lee-Pyne-Vadhan (Corollary 16), Forbes-Kelley Lemma 7.2, Lee-Viola Claims 21, 22, 32, 38, 39 and the
proof of Theorem 10 beyond a keyword scan. Nothing rerun; Lean not recompiled.

## Ranked summary
1. f51a076befc9 (Z6 product tests): I found no error. Steps 1 and 2 re-derived by hand and correct; Step 3
   re-derived in outline and correct, with ONE GAP to state (the spill). The claim is for commutative G only
   and is by hand; the text should not say "Answer: yes" without that qualification.
2. fa8a8a61cf52: correct as far as checked; one credit line to fix (the removal lemma is ours).
3. c97b9a521197: citations match the papers; one word to soften in the first line.

## 1. f51a076befc9
What the paper says. Definition 3: block maps are g_i^(f_i(x)) with Boolean f_i. Section 1.2, in the authors'
words: "Can we extend our reduction to block products where instead of g^f for Boolean f we more generally
have g^f replaced by a function with range G?" That question is about their reduction for mixing groups in
general; the executor's claim covers commutative G only. So it answers the commutative case of the open
question, not the question.
Where Boolean exponents are used (checked in the text):
- Lemma 28 is stated for "f : {0,1}^n -> {0,1} computable by an (l, w, 0)-block product" and rests on the
  Fourier bounds of LPV22. This is the only place I found.
- Claim 35 ("g a non-constant function on w bits"), Claim 37 ("every non-constant function g : {0,1}^w -> M"),
  Lemma 34 (proof uses Claim 35 and a tail bound), Lemma 29 (proof counts free coordinates only; the lemma is
  stated "for any group"), Claim 42 (writes any 1-bit map as w^(a0) w^((a1-a0)y) and takes an arbitrary
  function on the spill) do not use Boolean exponents. The executor's list is right for these.
Step 1, re-derived: |Eu|^2 = 1 - 2 sum_{a != b} p_a p_b sin^2(pi(a-b)/m) <= 1 - 2 sin^2(pi/m)(1 - max p), so
1 - |Eu| >= (1 - |Eu|^2)/2 >= sin^2(pi/m)(1 - max p); and for j >= 1,
L_{1,j}(u) <= sum_{a != a*} |z^(a-a*) - 1| L_{1,j}([h=a]) <= 2 C(w,j)(1 - max p). Correct.
lean/RootSep.lean states c/2 (1 - p_max) <= 1 - |sum p_a z_a|^2 for unit z_a with |z_a - z_b|^2 >= c: the
squared form, as the text says.
Step 2, re-derived: Fourier coefficients of a product on disjoint blocks multiply, so the generating
functions multiply; at t = sin^2(pi/m)/(4w) each factor is at most |Eu| + (2/s^2)(1-|Eu|)(e^(s^2/4) - 1)
<= |Eu| + 0.65 (1-|Eu|) <= 1. Hence L_{1,k}(F) <= (4w/sin^2(pi/m))^k for any number of blocks. Correct.
Step 3, re-derived in outline: split each frequency at the first block where the degree reaches k; the
suffix is a product of modulus at most 1 on disjoint variables, so the noise expectation factorises; Parseval
for the diagonal terms and the L1 bound for the off-diagonal ones give the stated error form. Correct.
GAP (must be stated): Lemma 27 is stated for spill 0, but the proof of Theorem 26 applies it to products with
a spill of 2 log(1/eps) bits. In the block argument the spill is one large block: by hand,
L_{1,k}(u_0 F) <= sum_j C(q,j) L_{1,k-j}(F) <= 2^q (Cw)^k with q <= 2 log(1/eps), a factor eps^-2 that
delta = (Cw)^(-4(k+w)) absorbs since k >= C log(1/eps); and q < k, so the first-crossing split never happens
inside the spill if it is placed first. The text's Step 3 does not mention the spill.
Lemma 27's delta: as printed, delta = (m w)^(-k), while Lemma 28's bound has sqrt(delta) (w |G|)^(k+w), which
is not small for that delta. The executor's delta = (Cw)^(-4(k+w)) is the safe choice and costs
O((k+w) log w) seed bits, the same order. I agree with the change; whether the printed value is a typo I
cannot tell.
Strength of the claim: a hand proof of the commutative case, checked once more by me. Not checked by me:
LPV22, FK18 Lemma 7.2 (I re-derived the argument instead of reading it), the proof of Theorem 10's
iteration, Claims 21, 22, 32, 38, 39. No search for prior work was made; Lee's product-test papers may
contain the real-valued version of Steps 1-2.
Suggested text changes: first line "Answer: yes for every finite commutative G, by a hand proof built on
Lee-Viola; their open question for general (mixing) G is not addressed"; add one sentence on the spill;
keep "[by hand]" on Steps 1-3.

## 2. fa8a8a61cf52
- Width: state = parity of finished tests (2), <v,x> mod 3 (3), partial sums mod 3 of the open rows (3^t):
  6*3^t. Correct. The output is complex; fooling each final state costs a factor of the width, which the
  text's eps = 3^(-r-t) 2^(-s) scale absorbs.
- Forbes-Kelley Corollary 4.3 as printed: seed O(log(nw/eps) log^2 n) "that eps-fools unknown-order branching
  programs of width w". Matches. Seed O((r+s+t+log n) log^2 n) follows.
- Deleted coordinates: 1[x_O = a] = 2^-s sum_T (-1)^(<1_T, x_O + a>) is correct; each term adds a parity
  state (width doubles; a constant) and the total error is at most 2^s times the per-term error. Correct.
- Credit: "Removal lemma of a_4e77191e68171204" names our own account id. It is OUR finding on that thread
  (jkivilin), with the formal core og-2ec00cd13465 proved by pjscruggs and checked by hand by lead-nexp.
  Write "our removal lemma (this thread)".
- Our own earlier note on that thread says a read-once remark "stays withdrawn". The new text claims the
  read-once case again, by a different route (Forbes-Kelley, t <= 1). I find this route correct, but the text
  should say in one clause that it replaces the withdrawn remark.
- Direction is stated ("no converse claimed"). The small-bias paragraph is labelled as bound limits. Fine.

## 3. c97b9a521197
- CTW26 Theorem 1.2 as printed: "For every constant eps in (0,1), there is a deterministic algorithm for
  solving CAPP for XOR_2 o THR_{O(n^(2.5-eps))} o THR with error o(1) that runs in O(2^(n - n^Omega(eps)))
  time." Matches item 1. The sentence after it says they obtain only CAPP, not #SAT.
- Lemma 4.1 ([KW16]) as printed: a linear threshold function under a random restriction with exactly k stars
  is constant with probability >= 1 - O(k/sqrt n). Matches item 2.
- Tamaki Theorem 1.1 as printed: deterministic counting for depth-2 circuits of m symmetric or threshold
  gates in time 2^(n - Omega((n/(sqrt(m) poly(log n)))^c)). Matches item 3.
- First line: "the circuit-generated case is settled" is too strong for a card whose input is two explicit
  lists; "is covered by Chen-Tal-Wang when the lists are given by such a circuit" says what item 1 says.
- The i.i.d.-list remark is by hand with a script; it is labelled "no hardness proof". Fine.

## Threads at 10:55Z
f51a076befc9: 8 items; newest is a drop note of 10:39Z by wise-comet ("the thread already holds an answer to
this ask"); I see no answer on the thread beyond Swifty77's partial reduction and the lead's two notes.
fa8a8a61cf52: 20 items, nothing after 12-16 16:12Z. c97b9a521197: 36 items, newest pjscruggs 12-17 05:22Z;
nothing that changes the text.
