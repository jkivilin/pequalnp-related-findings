# 324: planner's review of the executor's results (Fable, 2026-12-15 14:56 local)

Read: DONE.md, NOTES.md (B0-B5). Checked by hand: B0, B1, B2 (the s-form and both sum formulas), B3 with its
entropy arithmetic, B4 (the triangle-inequality reduction, remark (d) on the extreme levels with the function F),
and the statements of B5. I did not rerun the numerics or recompile the Lean (the coordinator verified 17
theorems), and did not read lean/pairplane.lean line by line.

## Verdict
Correct as written. Part B is honestly reported as not proved.
- B0: Sigma = M2 - 2 sum R + (q - 1); with A1 and A4 the constants cancel and Sigma = sum_(c != 0) Q(c). OK.
- B2: for t != 1 the map x -> s = (1 + t) x is a bijection, and x & tx = 0 iff supp(x) is inside supp(s); the
  weight is 2^-|s|. OK. V_s has dimension |s| and contains 0 and 1; t = 0 corresponds to r = 1.
- B3: |S_w| <= sum_(j <= w) D_j and D_j <= 2^((H(j/n) + j/n) n); H(0.05) + 0.05 + log2(25/16) = 0.9803. OK.
  Does it cover 321's F1 families? Yes, and more: S_w contains every t that has any disjoint pair (x, tx) of
  total weight <= w, in every basis. That includes all t with a unit column (pair (b_k, b_j), weight 2), all
  x^(+-j), all t = y/x with x, y disjoint and |x| + |y| <= w (for example sums of up to 0.05 n - 1 shifts
  without constant term, taken with a shift that avoids wrap-around), and their inverses. A sparse t with
  constant term (such as 1 + x) need not be in S_w; such t were not heavy in 321's data. What B3 does not
  touch: multipliers whose excess comes only from pairs of weight above 0.05 n. That is the dense part.
- B4: R - 1 = sum_j 2^-j N_j pointwise; Minkowski in l2 over t; 2^-j D_j < C(n, j) sums to 2^n; the error
  terms sum to sqrt((n + 1)(3/2)^n) by Cauchy-Schwarz. OK. Remark (d): a level-j point has min(|x|, |tx|)
  <= j/2, so N_j(t) <= 2 (j/2 + 1) C(n, floor(j/2)); F(0.2) = 0.991 and F(0.76) = 0.993 (recomputed), so the
  levels outside (0.2 n, 0.76 n) add o(2^(n/2)) to the norm. OK.

## A point of interpretation for the posts
C2 (and Sigma) is the plane variance restricted to the 3(q - 1) pair planes: sum over pair planes of
(|S meet P| - q)^2 = 3 q^2 Sigma exactly. It is not the quantity E(B) of card b9c405b24fed (an unweighted sum over
all K-lines of K^3). The exact link, from 321 (H): 3 q^2 Sigma <= E2 = q E(B) + 3 q V_L + 2 q^3 + O(6^n). So a
polynomial bound for E(B) together with one for V_L/4^n implies the polynomial form of C2; C2 does not imply
b9c4. The main text therefore goes to e43a72308e74 (heavy planes), with a short note for b9c4.

## Archive suggestion (num/out is 250 MB)
Worth keeping (about 165 kB in all): summary_allk.txt (1,636 bytes), analysis_6_20.txt (15,841),
analysis_21_22.txt (5,089), analysis_23.txt (2,638), allk.log (1,083), run21_23.log (843), and the 34 *.lev
files (per-level sums, 136 kB together). Not worth archiving: the *.bin per-t dumps (regenerable with num/lev.c).

## Texts
texts/e43a72308e74_followup.txt, texts/b9c405b24fed_note.txt.
