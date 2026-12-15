# NOTES 322: literature (step S2)

Read 2026-12-15 by the executor. Status tags: [read] = text read in the named source; [not read] = original
not accessible, statement taken from the named secondary source.

Notation: RM(r, m) = functions F_2^m -> F_2 of degree <= r; M = 2^(m-r) is its minimum nonzero weight.
"ratio" of f = wt(f) / 2^(m-r) for the degree bound r in use.

## 1. Kasami-Tokura 1970 (below 2 * minimum)

T. Kasami, N. Tokura, "On the weight structure of Reed-Muller codes", IEEE Trans. IT 16(6):752-759, 1970,
doi:10.1109/TIT.1970.1054545. Original [not read] (IEEE paywall). Statement as given in three secondary
sources that agree with each other [read]:

- Heering, Kaspers, Taranchuk, arXiv:2605.22958 (May 2026), Theorem 2.10 (Sec. 2.2), quoted:
  "Let f in RM(r,n) be a codeword (Boolean function) of weight strictly less than 2^(n-r+1). Then f is
  equivalent to one of the following codewords f' by an invertible affine transformation:
  1. f' = x1 x2 ... x_{r-d} (x_{r-d+1} ... x_r + x_{r+1} ... x_{r+d}), where n >= r+d and r >= d >= 3.
  2. f' = x1 x2 ... x_{r-2} (x_{r-1} x_r + x_{r+1} x_{r+2} + ... + x_{r+2d-3} x_{r+2d-2}),
     where n-r+2 >= 2d >= 2.
  In either case, f has weight 2^(n-r+1) - 2^(n-r+1-d)."
- Carlet, Sole, arXiv:2301.13497 (v3), introduction: same two forms with ranges "2 <= 2l <= m-r+2" and
  "3 <= l <= min(r, m-r)", stated for r >= 2; their Theorem 2 (attributed to MacWilliams-Sloane Ch. 15
  Th. 11): weights of RM(r,m) in [2^(m-r), 2^(m-r+1)) are 2^(m-r+1) - 2^(m-r+1-mu),
  1 <= mu <= max(min(r, m-r), floor((m-r+2)/2)).
- Carlet, AIMS Mathematics 9(5):10609-10637 (2024), doi:10.3934/math.2024518, Sec. 2: same forms.
Regime: all r, m; weight < 2M.
Cover consequence (by hand): form 1 is 1_{F1} + 1_{F2} with F1 = {x1..x_r = 1},
F2 = {x1..x_{r-d} = 1, x_{r+1}..x_{r+d} = 1}, both of codimension r; form 2 is supported in the single
flat {x1 = ... = x_{r-2} = 1} of codimension r-2. Affine maps send flats to flats of the same codimension.
So: every nonzero f in RM(r,m) of weight < 2M has support in at most 2 flats of codimension >= r-2.
(A nonzero f with ratio < 2 relative to a bound r has degree exactly r, since degree <= r-1 forces
weight >= 2M.)

## 2. Kasami-Tokura-Azumi 1976 (below 2.5 * minimum)

T. Kasami, N. Tokura, S. Azumi, "On the weight enumeration of weights less than 2.5d of Reed-Muller codes",
Information and Control 30(4):380-395, 1976, doi:10.1016/S0019-9958(76)90355-7 (crossref record read).
Original [not read]: Semantic Scholar lists an open-archive PDF on sciencedirect.com, but that site refuses
automated access (HTTP 403), and a direct download was not permitted in this session.
Statement as quoted by Abbe, Shpilka, Ye, "Reed-Muller codes: theory and algorithms", arXiv:2002.03317v2,
Sec. III-A, "Theorem 1 (Theorem 1 of [33])" [read]:
  "If r >= 3 and f in RM(m, r) satisfies wt(f) < 2.5 * 2^-r then, up to an invertible linear
  transformation, f = x1 g(x3,...,xm) + x2 h(x3,...,xm) + x1 x2 k(x3,...,xm), where deg(g) = deg(h) = r-1
  and deg(k) = r-2."
(The survey writes RM(m, r) for degree r, and wt is relative weight, so the hypothesis is
wt(f) < 2.5 * 2^(m-r) in absolute terms.) Remarks by hand: the form says f vanishes on the codimension-2
flat {x1 = x2 = 0}. "Linear" must be read as "affine" for f with f(0) = 1 (e.g. a flat through 0), so I
use it in the form: f vanishes on some affine flat of codimension 2. The survey's preceding sentence says
"for degrees larger than 3"; the displayed theorem says r >= 3. I only use r >= 3 with the degree
<= r-1 bound on the pieces.
Carlet-Sole (arXiv:2301.13497) cite the weights in [2^(c+1), 2^(c+1)+2^(c-1)] of RM(m-c,m) from
"[5, Page 392 and foll.]" [read]. Carlet 2024 (AIMS) Sec. 2 [read]: "The possible weights of the
codewords in the Reed-Muller codes of orders 3, ..., n-6 whose values lie between 2.5 d and 2^n - 2.5 d are
unknown, except for some functions that we shall describe". So no classification is known in the
card's range (2.5M, 4M]; I found no paper classifying or structuring words of weight in [2.5M, 4M].

## 3. Kaufman-Lovett(-Porat) (counting, constant degree)

arXiv:0811.2356v1 (Kaufman, Lovett, "The List-Decoding Size of Reed-Muller Codes", 2008) [read]; journal
version T. Kaufman, S. Lovett, E. Porat, IEEE Trans. IT 58(5):2689-2696, 2012 [not read; its Theorem 3.1 is
quoted in the Abbe-Shpilka-Ye survey].
- arXiv v1, Theorem 6: "Let 1 <= l <= d-1 be an integer, and let eps > 0. For any
  alpha in [2^(l-d-1), 2^(l-d) - eps], A(alpha) = 2^Theta(n^l)", A(alpha) = number of codewords of RM(n,d)
  (n variables, degree d) of relative weight <= alpha.
- Theorem 7: "For any integer 1 <= k <= d-1, A(2^-k (1-eps)) <= c1 2^(c2 n^(d-k)/eps^2), where
  c1 = (1/eps)^O(d/eps^2) and c2 = O(d/(d-k)!)."
- Lemma 8 (lower bound): the polynomials x1 x2 ... x_{k-1}(x_k + q(x_{k+1},...,x_n)), deg q = d-k+1, have
  relative weight exactly 2^-k.
- Lemma 10 (main technical lemma): if wt(f) < 2^-k (1-eps) then (-1)^f(x) = E_{a1..ak}[alpha_{a1..ak}
  (-1)^{f_{a1,...,ak}(x)}] with |alpha| <= 10/eps; combined with Lemma 11 (sampling), p is within distance
  2^-(d+2) of a weighted majority of l = O(d/eps^2) k-fold derivatives.
- Survey quote of KLP Theorem 3.1: (1/eps)^(c_r m^(r-l)) <= A_{m,r}((1-eps) 2^-l) <= (1/eps)^(C_r m^(r-l)).
Regime and relevance (by hand): counting for constant degree. The derivative representation is an
approximation (exact only up to distance 2^-(d+2)), with O(d/eps^2) derivatives, a number that grows with
the degree d; it is not "f is a function of c(k) lower-degree polynomials" with c independent of d.
For the card (degree about n) it gives no flat cover. The plan's memory item on KLP is therefore not usable
as stated. The card's ratio-4 words at exactly 4M include the KLP Lemma 8 family with k = d-2:
x1..x_{d-3}(x_{d-2} + cubic), which lies in one flat of codimension d-3.

## 4. Other counting results (quoted in Abbe-Shpilka-Ye survey, [read] there)

Abbe-Shpilka-Wigderson 2015 (IEEE TIT 61(10)) Thm 3.3 and Sberlo-Shpilka (arXiv:1811.12447) Thm 1.2, 1.4,
1.7: upper bounds on A_{m,r}(<= 2^-l) or on biased codewords. Counting only; no structure; not usable for
covers.

## 5. What this means for the card

- Weight < 2M (KT): cover by <= 2 flats of codimension >= r-2, all r.
- Weight < 2.5M (KTA, via the survey's quote): f vanishes on a codimension-2 flat (r >= 3).
- (2.5M, 4M]: no structural result known to me; weights there are unknown in general (Carlet 2024).
