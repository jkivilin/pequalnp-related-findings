# Side project 293: the 286 result with no hypothesis (card 61acf354c185), using the hub lemma L027

Written 2026-12-14 20:19. I posted nothing and handed in nothing.

## Result
`SP293.no_fixed_D (D : ℕ) (hD : 2 ≤ D) : SP286.dF (SP286.c0 (m := 4 * D)) ∉ SP286.cl D (SP286.Wn (4 * D))`
with no hypothesis: for D >= 2 and n = 4D + 1 holes (4D + 2 pigeons) the closure cl_D of W_n does not contain
d_b of the reference block. Standard axioms (propext, Classical.choice, Quot.sound), no sorry, no native_decide.

Change against 286: the family index. 286 had n = 4D holes under the hypothesis d <= (m+2)/2; here n = 4D + 1.
Reason: 286 measures degree on functions on the cube (after x^2 = x), the hub's PCDerivable measures total
degree of polynomials. A function derivation of degree d is simulated in polynomial degree d + 1 (X_j * p may
have degree d + 1 before it is reduced), so L027 gives the bound for 2 (d + 1) <= m + 2, that is d <= m / 2.

## Files
- `lean/Uncond.lean` (673 lines): 286's Reduction.lean without its hypothesis theorem, plus namespace SP293:
  `reduce`, `vanish` (a polynomial of degree <= B that is zero on the cube is derivable from the Boolean
  axioms in degree B), `low`, `swap`, `sim` (the simulation), `hyp` (the degree bound in 286's form,
  for 1 <= d and 2 (d + 1) <= m + 2), `no_fixed_D`. Imports SP293H.L027. Compiled with ./build.sh: exit 0,
  0 errors.
- `SP293H/`: copies of the merged hub modules PCToolkit, MomentExt, MomentReduction, DegreeBound, L027
  (1,524 lines); only the import lines are renamed (checked with diff). They are not built in the main
  tree, so build.sh compiles them here.
- `handin/no_fixed_D.lean` (2,193 lines, 100,559 bytes): everything in one file importing only Mathlib and
  PEqualNP.Defs, no #print lines. `lake env lean`: exit 0, 0 errors, 5.8 s (one run). A scratch copy with
  `#print axioms` for no_fixed_D and hyp: standard axioms.
- `bundle.py`, `build.sh`, PLAN.md.

## Notes
- The hub toolkit already had `pcDerivable_monomial_mul` and `pcDerivable_sum`; I use them.
- `hyp` needs d >= 1 (an axiom of degree 2 is used in degree d + 1). The application has d = 2D >= 4.
- There is no hub prove task with this statement that I know of; the hand-in file is prepared in case one
  is opened.
