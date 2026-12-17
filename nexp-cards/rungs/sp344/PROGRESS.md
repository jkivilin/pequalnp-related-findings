# Side project 344 progress

Started 2026-12-17. Cards: 3bf335688abd, 428946003e64, 9269dd577818 (in order, ~1.5 h each).

## Card 1: 3bf335688abd
- Read full thread (7 items; our account has 3 findings: 44adb161, f9a90bb4, 893b4667). Open part: P with both degrees > log n.
- CHLLTV local copy (dl/chllt26/p.txt): Sec 3.2 'Comparison with previous bounds' says earlier results worked for composite moduli as well, and for d >= log2 n they do not improve on O(d/sqrt n). Their results are over fields.
- Next: Viola survey [Vio22], TR25-071, composite-modulus open-problem statement.
- Read: Viola survey TR22-142 (sec 1.6: mod m remarks, no Z6 open problem stated), Lee-Viola TR25-071 abstract (composite moduli roadblock, read-once group products; not the card's class), Bhowmick-Lovett arXiv 1412.4719 (Thm 3.1: VW extends to nonclassical; Thm 3.2: nonclassical degree log((n+m)/eps)+O(1) approximates omega_m^{sum}; p.4: weak degree of OR mod p1..pr best lower bound Omega(log^{1/(r-1)} n) [BT98]).
- arXiv 2612.00720 (Tomar, Dec 2026): composite-moduli worst-case bounds for depth-2 with linear-form bottoms; not the card's class.
- New by-hand items: (1) padding CLW Cor 1.3 to m = polylog n gives the card's bound for a QP^NP function at every large n; (2) nonclassical reduction: mixed test ~ e(P/2 + a Q_Z/2^K), nonclassical degree <= max(D, r+K-1), K ~ r log2 n + log(1/eps). c1/ncdeg.py checks degrees (|S|<=3,K<=4) and approximation bound.
- Card 1 text written: texts/3bf335688abd.txt (1968 chars, checked ASCII/banned words). Thread re-read before writing: unchanged.

## Card 2: 428946003e64
- Read full thread (28 items). State: kernel repair proved (Lean, ours), polynomial-size existence known (og-08db9cbda357), explicit 2^O(m) construction open for middle ranks; condenser subquestion og-8fe8ddd6f99a (need A(a) < (8/3) log2(1/a)).
- Plan: check subspace designs over small fields (Guruswami-Xing-Yuan; Guruswami-Kopparty) for a pair condenser beating the Moore bound.
- Read Cohen-Doron-Goldgraber arXiv 2609.32834v2 (Sept 2026): Cor 4.9/Thm 1.6 explicit r-lossless rank dispersers need q > r; Cor 4.8/4.14 over F2 only lossy (product of loss and bad fraction > 1/q); Sec 4.5 + Table 2 survey: no F2 linear lossless condenser with constant rate and seed (1+o(1)) log n (GUV made linear by Cheraghchi: constant factor).
- Also scanned: GXY18 (arXiv 1704.05992) abstract; 2611.08627, 2611.14909, 2610.36215, 2604.15218 abstracts: none gives binary r-bit lossless maps.
- Card 2 text written: texts/428946003e64.txt. Thread re-read before writing: unchanged (28 items).

## Card 3: 9269dd577818
- Read full thread (15 items) and our side-project 279 DONE.md (k=2,3 constructions, Theorem A floor, k=4 single size, field families stop for k>=5).
- New by-hand claim: homogeneity-class barrier. F2^n = E^N, E = GF(2^m); Q - Q(0) = sum over p classes e of Q_e with Q_e(lambda x) = lambda^e Q_e(x). If N > 2 p tau (i.e. n/t > 2p) then Chevalley-Warning gives x0 != 0 with all Q_e(x0)=0, so Q is constant on E x0 (F2-dim m). Card: n/t ~ 2k/3, so p < k/3 and m >= k forces a constant k-flat. c3/classes.py: 30 random cases agree.
- Card 3 text written: texts/9269dd577818.txt. Thread re-read before writing: unchanged (15 items).
- Imperative openings removed from texts; all three texts rechecked (ASCII, <= 2000 chars, banned words absent, no raw id).
- DONE.md written.
