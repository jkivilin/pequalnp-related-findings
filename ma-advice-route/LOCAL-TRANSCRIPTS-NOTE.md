# Adaptive local ternary transcripts: conditioning instead of killing (working note)

Written 2026-12-12 12:12. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`local.py`, under fate, integer and rational
arithmetic); **paper** = their argument re-derived, with CHLLTV Corollary 3.4(3) as quoted in
note 135 and Lemma 3.2 (parity is versatile in characteristic ≠ 2) as stated in the paper.

## Verdicts

| item | verdict |
|---|---|
| (a) a fixed transcript is a rectangle over bundles | **correct** (proved; exact on 2,029 transcript classes) |
| the per-bundle bias bound 3^R·3·2^(−⌊B/(256E²+1)⌋) | correct (paper) |
| the pairing: transcript kept, fair fresh parity, each physical bit constant / logical bit / complement | **correct**; any pairing of opposite-parity points works, no distance condition is needed (proved; exact) |
| the union over bundles | correct: needs B (or s) above about 257·E²·(1.6·R + log² n) |
| (b) does it cover our e_(r+1) obstruction (20337386)? | **yes** (proved; exact identity). e_(r+1)(V) is not a function of local sums, but it is a function of a local transcript: with V spread over bundles the transcript just reads the bits; in general it asks for the local values e_j(V ∩ bundle) mod 3, j ≤ r + 1 |
| so the 1/4 obstruction of note 139 | stands only for the method it was stated for (restriction plus box). The combined method of this post handles that example. A generic sparse polynomial just above the threshold is still not covered (section 3) |
| (c) step 3 and the parameters | correct |

## 1. (a) The conditioning

- **Rectangle** (proved). Along a fixed transcript the questions are fixed, because each is
  determined by the earlier answers, which the transcript fixes. Each question constrains
  one bundle. So the inputs consistent with the transcript are a product of per-bundle
  sets, and given the transcript the bundles are independent and uniform on their sets.
  That the next question may depend on answers about other bundles does not matter.
  Script L1: 60 random adaptive protocols on 3 bundles of 3 bits, with the bundle and the
  equation of each question depending on all earlier answers: every one of the 2,029
  transcript classes is a product.
- **Bias** (paper). E_T|bias_i(T)| = E[(−1)^(parity_i)·σ(T)] with σ the sign of the conditional bias.
  For fixed values of the other bundles, T is computed by a tree of at most R tests on
  bundle i, each a system of ternary equations of degree ≤ E, with a sign at the leaves.
  Path indicators are combinations of phases ω^F with F of degree ≤ E and total mass ≤ 3^R
  (20336883). Parity is versatile over F_3, so Corollary 3.4(3) with p = 3, ℓ = 256E² + 1 gives
  (3/2)·(0.4)^⌊B/ℓ⌋ per phase, after fixing the leftover bits. Correct; their constant 3
  is safe.
- **Pairing** (proved; exact). In a bundle's set pair points of opposite parity in any way;
  |#even − #odd| points are left. Choose a pair with weight 2 or a singleton with weight 1,
  then a fair bit inside the pair: this is exactly the uniform law on the set, the fair bit
  is the parity up to a constant, and for a pair {u, v} each coordinate is u_t = v_t (constant)
  or differs (the parity bit or its complement). No relation between u and v is required.
  The transcript is unchanged since all points lie in the set. Script L2: exact for every
  bundle set of every transcript class above.
- **After the pairing.** Given T and the choices, every physical bit is affine in one logical
  bit, so P_T has degree ≤ D in the logical bits, z(T) is a constant, and the logical bits of
  the paired bundles are fresh fair bits. The outer bound applies. A bundle is unmatched
  with probability E_T|bias|, so all bundles are paired except with probability
  ≤ (n/B)·3^(R+1)·2^(−⌊B/(256E²+1)⌋). Correct.

## 2. (b) The e_(r+1) example

**It is covered** (proved). Let V be any set of variables and V_b its part in bundle b.
- e_t(V) = Σ over (j_b) with Σ j_b = t of Π_b e_(j_b)(V_b). So e_(r+1)(V) mod 3 is a function of the
  local values e_j(V_b) mod 3, j ≤ r + 1. Script L4: 2,000 random cases.
- Each local value is found by two questions "e_j(x_(V_b)) = a?", ternary equations of degree
  j ≤ r + 1 on one bundle. So ω^(e_(r+1)(V)) = z(T) for a transcript with R = 2(r + 1) questions per
  bundle and E = r + 1. With r = c·log₂ n the requirement is s ≫ E²(R + log² n) = O(log⁴ n):
  polylogarithmic.
- When V has one variable per bundle (the form used in note 139) it is simpler: one
  question per bundle reads the bit, and reading a bit leaves the parity exactly unbiased.
- So the suspicion "not a function of local sums, hence not covered" has a true premise and
  a false conclusion: the transcript model allows much more than sums.

**What this does to note 139.** The obstruction there was to "restrict until the ternary
degree is ≤ r, then box". It remains correct for that method. The method of this post is
different: it conditions on local information instead of killing monomials, and it handles
the symmetric example.

## 3. What is still not covered (my reading)

The two mechanisms together handle ω^(Q_sparse)·z(T)·(−1)^(P_T): monomials that the restriction
truncates, times anything computable from few local questions per bundle.
- A sum of S random monomials of degree r + 1 with S = 2^((1/4+ε)·log² n) is covered by neither
  proof (proved for the proofs, not for the statement): after keeping s positions per
  bundle about S·(s/B)^(r+1) = n^(ω(1)) monomials survive on the n·s/B kept bits, so the
  surviving polynomial is a dense generic form of degree r + 1 there. It cannot be
  truncated, and it is not a function of a transcript that leaves any kept bit of a bundle
  undetermined, since a generic form depends on every bit; a transcript that determines all
  kept bits of a bundle fixes its parity.
- Bit-reading questions are in fact harmless until all kept bits of a bundle are read (the
  parity of the unread bits stays fair), so polynomials whose surviving part touches fewer
  than all kept bits per bundle are fine however many monomials they have. The threshold
  where a random polynomial exhausts the kept bits is again about B^(r+1) up to
  polynomial factors, i.e. the same exponent 1/4.
So the frontier example is now "generic sparse", not "symmetric".

## 4. (c) Step 3

- Keeping a uniformly random s-subset per bundle: a set of j variables is kept with
  probability ≤ (s/B)^j (zero or smaller within a bundle), so E[1_survives·(B/2s)^j] ≤ 1 and the
  tail is (2s/B)^(r+1), as in note 139.
- The logical bit is the parity of the s kept bits plus a constant; questions restrict to the
  kept bits without raising the degree; steps 1–2 apply with s for B.
- After the pairing a surviving monomial has degree at most its number of kept variables,
  ≤ r, in the logical bits (two kept variables of one bundle become functions of the same
  logical bit). The field-control bound of note 138 then applies with Z = ω^(Q′)·z(T).
- Parameters: (2s/B)^(r+1) = 2^(−(βc − o(1))·log² n) for polylogarithmic s; the bias term needs
  s ≥ about 257·E²·(1.6·R + log² n); the outer term is exp(−n^(1−β−c−o(1))). The 1/4 is kept.
  Correct.

## Script

`local.py`: L1 rectangles; L2 the pairing; L3 exact expected biases for small bundles
(illustration; the general bound exceeds 1 at these sizes); L4 the locality of e_t.
