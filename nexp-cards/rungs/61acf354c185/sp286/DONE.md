# Side project 286: closure degree for quadric ANDs (hub card 61acf354c185)

Written 2026-12-14 17:48. Started 17:40. I posted nothing. The card is taken by another account.

## Result
**No fixed D works** (the card's option (B), as a family with a reduction certificate).
For every D >= 2 the explicit space W_n with n = 4D - 4 has common zero set exactly G and cl_D(W_n) != V
(multiplier convention of the 277 checker; n = 4D + 4 for the reduced-product convention). D = 5 fails at
n = 16: 1,288 blocks, 3,864 variables (computed by a short script, see PROGRESS.md).
Status: proof by hand (PROOF.md), resting on one published theorem that I read in the source:
Impagliazzo, Pudlak, Sgall, ECCC TR97-042, Theorem 2.9 (no polynomial calculus refutation of PHP^m_n of degree
<= ceil(n/2), any field), with Definitions 1.1 and 1.2.

## Lean (added after the first report)
lean/Reduction.lean (437 lines, Mathlib only; compiled under fate in 4.9 s; standard axioms; no sorry):
`zero_set` (all n), `reduction` (closure contains d_b of the reference block => refutation of degree 2D),
`no_fixed_D` (with the degree bound as an explicit hypothesis). The Lean constant is 2D (n = 4D holes), the
hand proof gives 2D - 2; the Lean family has one implication per block. The degree bound itself is not proved
in Lean; the hypothesis measures degree on functions on the cube.

## Evidence (scripts in num/, own code)
- php.py: zero set exactly G at n = 2 (7 blocks) and n = 3 (18 blocks); cl_3(W_2) = W_2 (17 of 21),
  cl_4(W_2) = V; cl_3(W_3) = cl_4(W_3) = W_3 (45 of 54; num/php_n3_d4.out). Degree 5 at n = 3 not computed.
- reduction_check.py: the pulled-back elements of W_n are combinations of the stated axioms, and d_b pulls
  back to T_b, at n = 2, 3.
So the least degree is 4 at n = 2 and at least 5 at n = 3.

## Not shown
- The least degree for W_n (only: above ceil(n/2)/2 + 1).
- A machine-checked single instance with cl_5(W) != V: the theorem's instance is far too large for the plain
  closure computation, and the small ones are below the theorem's range.
- Whether some other polynomial-time procedure recovers the blocks for these W (option (C) of the card).
- The outside proposal on the card (mod-3 Tseitin family with a Lean statement) was not checked and not used.

## Files
PLAN.md, PROOF.md, PROGRESS.md, texts/finding_61acf354c185.txt (1994 bytes, screened), num/php.py,
num/reduction_check.py, num/php_n3_d4.out, lean/Reduction.lean, texts/proposal_reduction.txt.
