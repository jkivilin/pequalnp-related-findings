# SP278 progress log

## 2026-12-14 ~14:00Z  (pass 1: literature + calculus)

Literature read (PDFs in dl/, text via pdftotext):
- GRSZ26 = Guo, Raj, Shangguan, Zhang, arXiv 2604.13431 / ECCC TR26-058 (FOCS'26). Lossless rank extractors need
  q >= poly(r) (non-prime; prime with quasi-poly loss). Over F_2 only DISPERSERS of size (c log r)^r * r(k-r)
  (Thm 1.7, via Thm 5.1 "field reduction by multilinearity of det": pick one coordinate row per row, d^r blow-up).
  Quote p.5: "Over fields of absolute constant size, such as F2, we do not know how to explicitly construct lossless
  rank extractors".
- CDG26 = Cohen, Doron, Goldgraber, arXiv 2609.32834v2 (2 Nov 2026). Strong subspace designs over every finite
  field with t = r, but A/n <= (1/q + gamma) r: over F_2 the average rank loss is ~ r/2 (lossy). Lossless only for
  q > r/delta (Thm 1.6). Their PV-Moore analysis (h = q) is the linear-algebraic GUV.
=> a poly-size lossless rank disperser/extractor over F_2 for all r is open in the literature (poly-time model).

Calculus available for the card (all F_2):
- condense: Moore-PV over F_2[X] (my T1): s-dim W, r' = ceil(s/c) symbols of l bits, bad primes <= r'(2^c-1)(k-1)/l.
- dualise: (n; r) <-> (n; n-r).
- brute force when r*(n-r) = O(m).
- Tool A (c = 1; Forbes-Shpilka style), Tool E (r' = 1; hashing, family 2^n).
Optimum of the recursion: log2(size) ~ (3/4) * min_x 2(1+x)/log2(x) ... = 1.87 log2(m)^2 (pjscruggs' 15/8 is
essentially optimal for this toolset). Target is coefficient 1. Gap is a factor 1.87 in the exponent.

Dead ends checked (details go to DONE.md):
- kernels "multiples of p^e" over F_2[X]: all squares g^2 defeat it (char-2 Wronskian).
- coordinatewise trace after a large-field condenser: diag(e1,e2,e1+e2) forms; any rowwise field reduction needs
  >= (2-2/Q)^r members.
- multiplication family {M_beta}: A(z) = z^2/t + (x0/t) z has Spec = everything but one point.
- "free conjugates" via Frobenius = automorphism at a place: forces r' >= residue degree of Q, no compression.
- small-bias kernels beta*Omega0: family 2^(2h) poly(n) for corank h (works, not enough).

Plan: write T1 proof + numeric check; recursion audit script; Lean for the two-matrix repair (single-subspace
dispersers suffice) and the duality lemma; obstruction lemmas; then part (2).

## 2026-12-14 13:35Z  (pass 2 resumed by a new agent; previous "~14:00Z" stamp above was really ~13:20Z)
- Re-read brief, cards, our posted findings (rungs/428946003e64, rungs/de14fbdbef58), parent 49508f66dc63 thread.
- Lit search 2026: Goyal-Guruswami FSTTCS 2026 "Exponentially improved explicit lossless rank dispersers over small
  fields" exists (FSTTCS accepted list) but no public text found (arXiv API, ECCC 2026 listing, author page): UNREAD,
  title only. Also seen (unread): Brakensiek et al. "Explicit subspace evasive sets via subspace designs" arXiv 2611.14909,
  Andrews-Garg ECCC TR26-072 (variety-evasive families). Nothing found claiming lossless F2 rank condensers at constant rate.

## 14:50Z  analysis notes (pass 2)
(1) Cost calculus of condense+dualize: a pair-condenser (n;s)->((1+a)s) with seed c(a)*log2 n gives total
    log2|family| ~ (3/8) c(a)/log2(1/a) * L^2 (levels from L down to L/2; brute force once n*s <= C m).
    Target coefficient < 1  <=>  c(a) < (8/3) log2(1/a) for some a<1.
    PV/T1/GUV/CI: c(a) = 2(1+1/a) (the 2 = log(S*K) with S ~ a K in steady state)  -> min 1.866.
    If c(a) = kappa(1+1/a): need kappa < 8/(3*2.489) = 1.0714 (min of (1+1/a)/log2(1/a) is 2.489 at a~0.28).
    So the precise missing tool: an F2-linear pair condenser whose bad-seed count is 2^c*K^{1+o(1)} instead of
    2^c*S*K/c (T1 Moore-determinant degree). GK16 folded-RS designs have bad count ~K/a (c(a)=1) but need q>K.
(*) For the parent card the real need is a hitting set {B_j}: every A has A+B_j invertible. Shown: the Schur
    complement recursion B = C^T B' C reduces to "K with A|_K nondegenerate", which at k = rank A is exactly the
    pair disperser; slack on the kernel side is paid back by an exact condition inside Im A (no free lunch).
    Lower bound: any family needs >= m+1 members (independent eigenvector trick); field multiplications need all.
(2) Subcube + pigeonhole lemma: if each blank admits a label split with wrong-side position density < 1-2^{-3/8}
    (~0.229), the collision holds (pigeonhole over 2^1024 split classes is a constant). Does not cover balanced
    labels. Heuristic: small-support pair families cannot beat pseudo-random schedules (need ~4^{-f} density).
Plan: scripts t1check.py, recursion.py, rowwise.py; Lean two-matrix repair + T1 divisibility core; DONE.md.

## 15:00Z  reviewer feedback (via coordinator) -- acted on
- Correction to the pass-1 line "(3/4) * min_x 2(1+x)/log2(x)": correct form is (3/4)*min_x (1+x)/log2(x) = 1.867
  at x = 1/a ~ 3.59 (with the PV seed 2(1+x) log n per level and (3/8) per unit of a). Same number, fixed formula.
- Two-matrix repair dropped (squares the family). Keep one common seed for U,V.
- Gap to be stated as ONE lemma (per-level seed a*log(scale) -> coefficient (3/8) a/log2(x)); PV a = 2(1+x)
  from l = c + log r' + log k; removing either log gives 0.934 < 1. Next: check whether the Moore-determinant
  degree bound is attained (subfield-type subspaces) or a seed set with better bad/total ratio exists.
- Fetch Goyal-Guruswami FSTTCS 2026 from LIPIcs/DROPS. Then T1 proof + recursion audit script; no Lean for
  duality/two-matrix. Then part (2): read 5cfe17ebbb6e thread (asymmetric splice).

## 14:45Z
- t1check.py (fate, 2G): 9 small cases, 300 random U + hill climbing each: certificate det N' nonzero always,
  every bad prime divides it, #bad <= D/l always. Small cases have fewer primes than D/l: not a tightness test.
- recursion.py (running, fate 2G): T1 variant log2|F|/L^2 = 1.619, 1.722, 1.784, 1.832, 1.839 for
  L = 32..512 (slope between consecutive L: 1.757, 1.805, 1.848, 1.842), alpha* ~ 0.275; idealised 1.867.
- Read 5cfe17ebbb6e thread (cards/5cfe17ebbb6e.json). Next: T1 write-up into DONE.md draft, then part (2).

## 15:20Z
- recursion.out complete: T1 1.854 at L=1024 (slope 1.859, limit 1.867); one-log-shaved 0.936 (limit 0.933).
- DONE.md draft: part (1) R1-R5 written (T1 proof, Lemma C + audit table, Lemma F, literature incl. GG26
  Thm 20 time (qr log k)^O(r^2), parent-need notes). Now part (2): 5cfe17ebbb6e.

## 15:30Z part (2) findings (5cfe17ebbb6e)
- Theorem S (proved on paper): splice holds if every blank's x-lists depend only on its x-part and the colour
  is any function of the syndrome (more generally of (Hx, Lx), L linear of rank O(r/log r)); y-lists arbitrary.
  Proof: rank lemma (site set of density > 2^-k + (d-1)/q has column codim < k; most common list -> codim <= 11)
  + polynomial method (codim-k "separated" syndrome systems have <= sum_{i<=k} C(r,i) members) -> pair of
  syndromes sigma' - sigma in V_sigma; then pick beta1 first and b inside its free y-set. Holds for q >= 2^23.
- Circularity diagnosis: with lists depending on the whole blank, the x-side wants the SECOND blank fixed first,
  the y-side wants the FIRST blank fixed first. Theorem S breaks it because x-lists ignore y.
- Lemma X: for x-only schedules the splice is sandwiched between PX(15) and a transversal condition (pure x-side).
- Lemma D: dense palettes (g*phi > 2^-3/4) give the splice / collision for arbitrary schedules (random subcube).

## 15:35Z
- part2check.py (fate 1G): R6 ratio max 0.969 < 1 on q=8,16; R7 k=1 exhaustive r=2..4 gives 1+r (tight).
- findings/ drafted: finding_428946003e64.txt (1831 B), finding_5cfe17ebbb6e.txt (1951 B),
  finding_de14fbdbef58.txt (1568 B), proposal_extends_428946003e64.txt, proposal_extends_5cfe17ebbb6e.txt.
- Tried to extend Theorem S to x lists depending on the whole blank (syndrome colours): not proved; the
  y step needs the first blank not to learn B from x1 = X2 + a; recorded as the proposal for 5cfe17ebbb6e.

## 15:37Z
- T1Core.lean compiles (fate 10G): bad_prime_dvd_det, card_bad_mul_le; axioms propext, Classical.choice,
  Quot.sound. Moore nonvanishing is a hypothesis.
- DONE.md finalised: ranked results, files, appendix with the five texts (all <= 2000 bytes, screened words absent).
