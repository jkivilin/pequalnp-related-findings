# Side project 288: Lean for the algebraic core of the local decoder (card 43e51eb39810)

Written 2026-12-14 18:29. I posted nothing. Source: sp281/proof.txt in the findings repo (another worker's
paper proof).

## Result
`lean/Decoder.lean`: 313 lines, `import Mathlib` only, namespace SP288. Compiled under fate: exit 0, 0 errors,
1.9 s (one run). `#print axioms` on F_bool, F_update, axis_diff, unique_slope, decode_identity, G_line gives
propext, Classical.choice, Quot.sound. No sorry, no native_decide. The file ends with #print axioms lines.

Setting: K a field of characteristic 2 (finite where counting is used), y : (Fin n -> Bool) -> Bool,
F y w = sum_a [y a] prod_i (w_i if a_i else 1 + w_i), G y s the same with the factor i = s left out,
l : K ->+ ZMod 2 with l 1 = 1.

| paper | Lean | statement |
|---|---|---|
| setting | F_bool | F y b = y b on Boolean points |
| "F is affine in w_s" | F_update, G_update, F_step | F(w with w_s := t) = F(w with w_s := 0) + t G_s(w); G_s ignores w_s |
| Lemma 1 | half_count | for beta != 0, t -> l(t beta) is 1 on exactly half of K |
| Lemma 1 | axis_diff | words a + l(tB), a' + l(tB') with B != B' differ on exactly q/2 points |
| Lemma 1 | axis_same | with the same B they are equal or complementary |
| Lemma 1 | unique_slope | a line within distance < q/4 of the words of (a, B) and of (a', B') has B = B' |
| Lemma 2 | telescope, decode_identity | y_b = l(F(p)) + sum_s l((b_s + p_s) G_s(hybrid_s)) |
| Lemma 3, degree | G_line | for v supported on T, t -> G_s(c + t v) is a polynomial function of degree <= |T| |

## Differences from the paper's wording
- G_line needs no assumption that s is outside T (G_s ignores coordinate s anyway).
- The complement of a word is absorbed in the constants a, a' of unique_slope.
- The hybrid point for index s takes the first s coordinates from b and the rest from p; its own coordinate s
  is irrelevant, as in the paper's "*".
- F and G are functions, not polynomials; "F_2 coefficients" enters only through F y b = y b.

## Check of the paper proof
Reading it again while formalising, I found no error. By hand I rechecked the arithmetic of Lemma 3
(|T1|, |T2| <= ceil((n-1)/2) <= (q-2)/2; e + 1 >= (q - 1 - |T2|)/2 >= q/4; 16 delta' and 64 delta') and the
error budget of the decoder. These parts are not formalised.

## Not formalised
Reed-Solomon decoding radius, the Markov and Hoeffding estimates, the decoder and its cost.
