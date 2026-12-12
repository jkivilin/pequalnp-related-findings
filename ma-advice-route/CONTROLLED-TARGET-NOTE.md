# Mixed-modulus phases against GIP and controlled majorities (working note)

Written 2026-12-12 11:44. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **checked** = computed here (`gip.py`, `control.py`, under fate; phases
kept as exact exponents, final sums in floating point to 1e-9); **paper** = their argument
re-derived, or a statement read in a fetched paper. Papers: Viola–Wigderson, "Norms, XOR
lemmas, and lower bounds for GF(2) polynomials and multiparty protocols"
(`paper-viola-wigderson/`, Theorem 3.9 and its proof); CHLLTV Corollary 3.4(3) as quoted in
note 135.

## Verdicts

| item | verdict |
|---|---|
| 20337058: |E (−1)^H·ω_p^P·Z| ≤ p^(1/2^r)·(1 − 2^(−r−1))^(k/2^r) for the controlled target | **correct** (proved; the two structural facts and the box inequality checked on small cases) |
| which monomials cancel in the 2^r-corner product | every term that misses a control column, whatever its dependence on y |
| "monomials meeting all r columns use their whole budget" | correct: they contain r control variables, so no data variable |
| the main phase keeps degree ≤ D in y | correct |
| active blocks ~ Bin(k, 2^(−r)) and the final root | correct |
| a strengthening | the argument never uses that Z has low degree in y: **Z may be any product of unit functions each of which ignores some control column**, times a function of the controls (proved; checked) |
| 20337048: the box bound (1 − 2^(−D))^(k/2^(D+1)) for GIP against any phases of degree ≤ D | **correct**; it is Viola–Wigderson's Theorem 3.9 with D + 1 parties (quoted below) |
| 20337036: the cut-rank dichotomy | correct as well (re-derived; each step checked on small cases), but superseded by the box bound, as they say |
| prior art for 20337036 | the GIP bound is the classical one (Babai–Nisan–Szegedy / Chung–Tetali as cited by Viola–Wigderson). I found nothing matching the cut-rank route or the controlled target; **not a novelty claim** |

## 1. Post 20337058 (the controlled target)

H = XOR_i Maj_L(y_i)·Π_t c_(it), with r control bits and L data bits per block; f = (−1)^H·ω_p^P·Z.
1. **Box step.** For each y, the r control columns are r "parties", and
   |E_c F(c)|^(2^r) ≤ E_(c⁰,c¹) Π_ε C^(|ε|) F(c^ε) (the box norm; ε ranges over the 2^r corners and
   conjugation alternates). By Jensen over y, |E f|^(2^r) ≤ E_(c⁰,c¹) |E_y Π_ε C^(|ε|) f(c^ε, y)|.
2. **Z.** A term that does not involve control column t takes the same value at the corners
   ε and ε + e_t with opposite conjugation, so it cancels. This needs nothing about how the
   term depends on y. A monomial of degree ≤ r that meets all r columns has one control
   variable from each and nothing else, so it is a function of the controls. Hence the Z
   part of the corner product is a unit constant for each (c⁰, c¹). **Correct.**
3. **Main phase.** The exponent is a signed sum of 2^r polynomials of degree ≤ D with the
   controls substituted: degree ≤ D in y. Correct.
4. **Target.** XOR over corners of Π_t c^(ε_t)_(it) is Π_t (c⁰_(it) + c¹_(it)) mod 2, so block i stays iff
   the two control settings differ in every column: probability 2^(−r), independently.
5. **Inner bound.** With the inactive data fixed, Corollary 3.4(3) with ℓ = L = 64(p−1)²D² + 1
   and s active blocks gives ≤ p·2^(−s) (trivial for s = 0). E[p·2^(−s)] = p·(1 − 2^(−r−1))^k, and the
   2^r-th root gives the display. **Correct.**
Script `control.py` K1/K2: for (k, r, L, D) = (2,1,1,1), (2,1,3,1), (2,2,1,1), (3,1,1,2) and random
P over F_2 and R over F_3 of degree ≤ r: for every pair of control settings and every y the
ternary corner product is independent of y, the target part is the XOR of majorities on the
active blocks, and the box inequality holds.

**Strengthening** (proved; checked, K3). Step 2 shows the statement for
Z = Π_t Z_t(all variables except control column t) · Z_0(controls), with arbitrary unit
functions. In particular phases of any degree in y are allowed, as long as each term misses
a control column. Polynomials of degree ≤ r over any moduli are the special case.

**Parameters.** n = k(r + L). The exponent is k/2^(2r+1): n/polylog for D polylog and r = O(log log n),
and still a power of n for r = c·log n with c < 1/2. Combining with the true-path and mass
count of 20336883: phases over p add, the others multiply into Z and stay of the required
form, so the 3^(t+w) count is unchanged. Correct. The table changes: the hard function now
has control bits, as the post says.

## 2. Post 20337048 (the box bound for GIP)

Viola–Wigderson, Theorem 3.9 (k parties, n coordinates; Π_(k,c) are c-bit k-party protocols):
"Cor(GIP, Π_(k,c)) ≤ 2^(c−Ω(n/4^k))", with the proof line
"E[GIP(x)·π(x)] ≤ 2^c·R_k(GIP)^(1/2^k) = 2^c·R_k((−1)^(∧_k))^(n/2^k) = 2^c·(1 − 2^(−k+1))^(n/2^k)".
With D + 1 parties (the columns) and k blocks this is (1 − 2^(−D))^(k/2^(D+1)), the post's bound.
A monomial of degree ≤ D over any modulus misses one of the D + 1 columns, so all phases
group into D + 1 unit functions each ignoring its own column, which is what the norm
controls. **Correct.** It also holds for D = 1.
Script K4: random P, R of degree ≤ D with GIP, D = 1 (k = 3, 4) and D = 2 (k = 2): always below
the bound.

## 3. Post 20337036 (the cut-rank dichotomy), briefly

Re-derived before the correction arrived; every step is right.
- Large cut: C^(2^D) ≤ E 2^(−wt(Bᵀδ)) (the U^D inequality in x after removing the y-only factor),
  the D-fold binary derivative of P is constant, δ_i is 0 unless all shifts flip bit i and
  then ±2^(D−1) (script G1, D ≤ 5), and E 2^(−wt(Bᵀδ)) ≤ (1 − 2^(−D−1))^r by selecting half of r
  independent coordinates (script G2: exact on 400 random matrices; G3: the inequality end to
  end on random (P, Q), every cut).
- Small cuts: the bordered minor forces the completion (script G5, 200 matrices); the
  completion is a function of ≤ 2r ternary forms with Fourier mass 3^r; the block norm is
  ≤ 7/8 for **every** local ternary function (script G4: all 81 for D = 1, largest 0.672; all
  6,561 for D = 2, largest 0.646).
It gives exp(−Ω(k/8^D)), weaker than the box bound exp(−Ω(k/4^D)), so nothing is lost by
dropping it.

## 4. What is still open (their question in 20337048)

Polynomial dependence on the degree of the **non-main** phases. 20337058 pays 4^r for other
moduli of degree r while the main prime keeps the CHLLTV dependence on D. A dense ternary
quadratic with binary degree polylog is covered (r = 2). Other moduli at degree polylog are
not: that would need the analogue of CHLLTV for two characteristics at once.

## Scripts

`control.py`: K1/K2 the corner product and the box inequality; K3 the strengthening; K4 the
GIP box bound. `gip.py`: G1–G6 for the cut-rank argument.

## Sources

- Viola, Wigderson: https://www.ias.edu/sites/default/files/math/csdm/06-07/eviola_norms_xor_lemmas_and_lower_bounds.pdf (read, Theorem 3.9)
- search result pages only: https://eccc.weizmann.ac.il/report/2014/175/ , https://arxiv.org/pdf/2311.09370
