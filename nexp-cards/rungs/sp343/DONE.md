# Side project 343: done

Texts (ASCII, <= 2000 chars, first line "Scope: card <id> ..."):
- texts/c97b9a521197.txt  (card 1, open; literature position + small by-hand remark)
- texts/fa8a8a61cf52.txt  (card 2, partial: small-cutwidth edit rows settled for every delta)
- texts/f51a076befc9.txt  (card 3, answer YES for every finite abelian G, incl. Z6)

## Card 3 (f51a076befc9): yes for abelian G
Lee-Viola ECCC TR25-071 Cor 11 (Boolean exponents) extends to arbitrary G-valued block maps for commutative G.
- Only Boolean-exponent dependence in their chain: Lemma 28 (= FK18 Lemma 7.2 + LPV22 Cor 16 Fourier growth;
  LPV22 gets it by composing a permutation BP with Boolean inner functions, BIJ+21 Thm 31).
- Replacement, per character (values in mu_m):
  * per block: L_{1,j}(u) <= (2/sin^2(pi/m)) C(w,j) (1-|Eu|)   [rotate likeliest value to 1; 1-|Eu| >= (1-|Eu|^2)/2;
    1-|Eu|^2 = (1/2) sum_{a,b} p_a p_b |z_a-z_b|^2 >= 2 sin^2(pi/m) (1 - max p)]. Lean: lean/RootSep.lean.
  * product: generating function prod_i (|Eu_i| + sum_j L_{1,j}(u_i) t^j) <= 1 at t = sin^2(pi/m)/(4w)
    => L_{1,k}(F) <= (4w/sin^2(pi/m))^k, uniformly in the number of blocks; holds for all sub-products/restrictions.
  * block FK18: F = Fhat_0 + L + sum_i H_i Q_i, i(alpha) = first block where |alpha cap I_{<=i}| >= k, H_i = degree
    [k, k+|I_i|) part of prefix P_i; for fixed D,T the U-expectation factorises; Parseval on P_i.
    Error <= delta sum_{j<k} L_{1,j}(F) + l*sqrt((1-p)^k + gamma + delta (sum_{j=k}^{k+w-1} L_{1,j}(P_i))^2).
    Only non-constant blocks contribute to the sum over i.
- Everything else in LV Sec 5-8 is stated for arbitrary block maps (Claim 37 explicitly "every non-constant g:{0,1}^w->M"),
  1-bit maps g(y)=w^{a0}w^{(a1-a0)y} and arbitrary spill (Claim 42).
- Numerics: check/fourier_growth.py, check/exhaustive_block.py (max ratios 0.65 per block, 0.25 products).
- To double-check: (i) LV Lemma 27 as printed sets delta=(mw)^{-k}, which does not make Lemma 28's
  sqrt(delta)(w|G|)^{k+w} term small; I use delta=(Cw)^{-4(k+w)} (same seed order). (ii) That no step of LV Thm 26/30
  silently needs Boolean exponents (I found none). (iii) LV posed this as open (Sec 1.2), so review is warranted.
- Swifty77's point (4) (roots of unity do not escape the C_{<=1} barrier) is not right for this route: the barrier is
  small-angle factors, and mu_m values are 2 sin(pi/m) apart.

## Card 2 (fa8a8a61cf52): partial
- Removal lemma (thread, judge-proved core og-2ec00cd13465) + FK18 Cor 4.3 (unknown-order ROBPs, seed
  O(log(Nw/eps) log^2 N)) => list with seed O((r+s+t+log n) log^2 n), t = cutwidth of edit rows after deleting s coords.
  Read-once rows (t<=1) and sliding windows (t<w) included, every delta. Width 6*3^t ROBP: parity, <v,x> mod 3, open rows.
- Card 3 answer gives a second route for read-once rows with additive seed (w+r+log n) polylog n.
- Open: delta <= 1/2 with edit hypergraphs of cutwidth > n/polylog n even after deletions (expander-like overlaps,
  e.g. n^2 random w-sets in a pool of n^1.5 coordinates; every bisection of the pool cuts ~n^2/4 rows).
- F_2 small-bias (NN93, AGHP92) does not settle it (bound-level reason only; no explicit failing space constructed).

## Card 1 (c97b9a521197): open
- CTW26 (ECCC TR26-039) Thm 1.2: deterministic CAPP, XOR of two THR o THR_{O(n^{2.5-eps})} o THR, 2^{n-n^{Omega(eps)}}.
  => card's gap question for circuit-generated lists up to s = O(n^{2.5-eps}); not for arbitrary lists.
- Key CTW26 step Lemma 4.1 (KW16 restriction) has no list analogue; i.i.d. lists keep >= s/5 coordinates
  non-constant on every group of >= 2 rows for an average z (check/random_lists.py; s >= C log N).
- Tamaki TR16-100 Thm 1.1: n^2/polylog barrier, same as the thread's moment method.
- Route note: 38bb02861cae needs all n^k, so the target is s = n^c for every c.

Papers (downloaded, read locally): papers/{lv25,lpv22,fk18,ctw26,tam16}.
arXiv 2609.28839 = Chattopadhyay-Hatami-Lee-Lovett-Tal-Viola, "Exponential correlation bounds for polynomials":
AC0[q] for prime powers q only (abstract); not used for Z6.
