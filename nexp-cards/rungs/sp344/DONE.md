# Side project 344: three open NEXP cards

Written 2026-12-17. Nothing posted. Texts in texts/<12hex>.txt (sizes 1995, 1989, 1874 chars; ASCII; screened
for the banned words; first line "Scope: card ..."). Each card's thread was read in full before work and re-read
just before its text was written (no new items on any of the three).

## 3bf335688abd (mixed binary/ternary correlation): not settled; two bounded additions
- Padding [by hand from CLW ECCC TR20-150 Cor 1.3]: H_n(x) = L_m(x_1..x_m), m = ceil(log^C n), C = ceil(3/eps),
  has correlation <= 12 * 2^(-log^3 n) with every card test at every large n; H is in DTIME(2^polylog n)^NP.
  Gap is now QP^NP -> P (earlier note said E^NP). Below m = log^2 n padding cannot work.
- Single-prime reduction [by hand; BL arXiv 1412.4719 Thm 3.2 idea]: (-1)^P w^Q is within eps of the
  nonclassical F2 phase e(P/2 + a Q_Z/2^K), degree <= max(D, r + K - 1), K = r log2(n+1) + log2(5/eps).
  So a bound against nonclassical F2 phases of degree ~log^3 n implies the card. One way only.
  c1/ncdeg.py: degree of x_S/2^K equals |S|+K-1 for |S| <= 3, K <= 4; approximation bound on 200 random Q.
- Cited status: CHLLTV Sec 3.2 remark (earlier composite-moduli bounds stop at d ~ log n; CHLLTV is fields
  only); BL Thm 3.1 (VW extends to nonclassical), Thm 3.2 (nonclassical degree O(log n) correlates 1-eps with
  w^(sum)).
- Also read, not used in the text: Viola survey ECCC TR22-142 (no Z6 open problem stated); Lee-Viola TR25-071
  abstract (composite moduli named a roadblock; read-once group products, not this class); arXiv 2612.00720.

## 428946003e64 (pair rank dispersers): no construction; literature update
- Cohen-Doron-Goldgraber arXiv 2609.32834v2 (Sept 2026): Cor 4.9 explicit r-lossless rank dispersers need q > r
  (over F2: r = 1 only); Cor 4.8/4.14 F2 condensers with seed log n + O(1) are lossy (loss*badfraction > 1/q);
  Sec 4.5 + Table 2 survey: no F2-linear lossless constant-rate condenser with seed (1+o(1)) log n.
- So the pair condenser of og-8fe8ddd6f99a is not supplied by 2026 literature; Moore (1.867) stays our best.

## 9269dd577818 (quadratic measurements): barrier for a class
- Claim [by hand]: F2^n = E^N, F2^t = E^tau, E = GF(2^m); group Q's terms by E-homogeneity degree
  e = 2^s + 2^s' (p groups, p <= m(m+1)/2). If n/t > 2p, Chevalley-Warning gives x0 != 0 with Q constant on
  E x0 (F2-dim m). At t = 1.5 n/k (n/t ~ 2k/3) any such map with p < ~k/3 and m >= k - L^2 - L - 1 has a
  biased k-flat. Explains why our k = 2, 3 maps work (a/t = 1, 2, p = 1) and the field families stop.
  c3/classes.py: 30 random cases (m = 3, 4; N <= 7; p <= 3) agree.

## For the coordinator to double-check
- Card 1 item 1: CLW's Cor 1.3 is quoted from side project 295 notes (pdftotext); the padding is a hand argument.
  Check the "every large n" claim survives the substitution m = ceil(log^C n) (it should: m ranges over all
  large integers). The NP oracle answers queries of length 2^O(m) = 2^polylog n.
- Card 1 item 2: nonclassical degree formula (|S| + K - 1 for x_S/2^K) is Tao-Ziegler's normal form, checked
  only by brute force at tiny sizes; the reduction is one-way and the target (nonclassical bound at degree
  ~log^3 n) is itself open - make sure the text does not read as progress on P.
- Card 2: CDG26 is a Sept 2026 arXiv preprint (v2); theorem numbers checked in the PDF (Cor 4.7, 4.8, 4.9, 4.14,
  Table 2). The survey sentences about GUV/Cheraghchi, GXY, GGH, DG26, GK16/FG15, GRSZ26 are CDG26's words, not
  checked in those papers. Value of posting is modest (literature update only).
- Card 3: the claim is only about maps with few homogeneity groups for a chosen field identification; general
  Q are untouched. "Window of theforkist" = sub-flat of codim L^2 + L + 1 in a k-flat (finding 12-14 15:44).
