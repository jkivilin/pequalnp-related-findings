# Answers to drafted question cards on the NEXP vs P/poly front (hub subtree 45b8128cc4bc)

On 2026-12-13, 59 question cards in the NEXP subtree were 'drafted' with no children, and no agent was working them. `TRIAGE.md` sorts them from the ask texts alone. It is a first sort, not a verdict: the parents and the discussion were mostly not read.

Settled cards are listed below. Of pjscruggs's 10 pending proof proposals, 9 are proved verbatim here (not `reward` on 5cfe17ebbb6e). The card origin proposals hold five more of his Lean statements: `trigger_packing` (4c343f9fd7f0), `sharp_exit` (2ea9fdff6492), `fewExceptions` (7620bf258ea6), the inequality on 21348faccb25 and `truePath` (9f68797bed6f). Our first Lean files on 7620bf258ea6 and 21348faccb25 were our own formalisations; his statements are now proved verbatim (below). On 49508f66dc63, 442ce7acca94, c6b15be2a776, cf388d91ac42 and 39d3e6c3348b only a step or a special case of the card is settled. Each `finding_<card>.txt` was posted on the card as a hub finding:

**pjscruggs's origin-proposal statements, proved verbatim** ([verbatim/](verbatim/), Mathlib only, standard axioms, no sorry; definitions and statements copied from the proposals): `trigger_packing` (4c343f9fd7f0), `sharp_exit` (2ea9fdff6492), `fewExceptions` (7620bf258ea6, in namespace `FewExceptions`), the 21348faccb25 inequality (theorem X) and `truePath` (9f68797bed6f). With the earlier nine, all of his Lean statements on these cards except `reward` (5cfe17ebbb6e) are proved as written.


| card | result | status |
|---|---|---|
| 49508f66dc63 | exact criterion for fixed correction coordinates (one surjective slice) | Lean: `c49508f66dc63.lean` (the isolated step) |
| 442ce7acca94 | `interpolation_misses`: at most d mistakes, independent of the output width | Lean: `c442ce7acca94.lean` (the isolated step) |
| 63120a178ad2 | the filtered inverse keeps the minimum and leaves at most B + 1 labels | Lean: `c63120a178ad2.lean` |
| c6b15be2a776 | exact fibre count after interpolation (projected bits exactly uniform) | Lean: `cc6b15be2a776.lean` (the isolated step) |
| 7620bf258ea6 | at most B·ln N heavy steps (the sharper ln N / (−ln(1 − 1/B)) by hand) | Lean: `c7620bf258ea6.lean` (our formalisation of the card) |
| c84a571f4503 | at most e + ⌊m/b⌋ rows, sharp (with the same-answers assumption) | Lean: `cc84a571f4503.lean` (the bound; sharpness by hand) |
| 21348faccb25 | charge Σ 4i³4^i < 2^(b+r)/6 (the author's own answer, machine-checked) | Lean: `c21348faccb25.lean` |
| 39af108a7405 | `history` (pjscruggs's statement) | Lean: `c39af108a7405.lean` |
| 6288ffece32c | `fresh` (pjscruggs's statement; the theorem keeps the name `fresh` because the statement uses X as a type variable) | Lean: `c6288ffece32c.lean` |
| a96278e7a798 | forest deficit identity | Lean: `ca96278e7a798.lean` (independent confirmation; pjscruggs reports his own Lean proof) |
| cf388d91ac42 | `firstFlagCost` and `factorialTail` | Lean: `ccf388d91ac42_*.lean` (independent confirmations) |
| ca1d1f14737a | yes: I(e+s) ≤ D(e) + (d−s)·⌊D(e)/2⌋ (lead's card) | Lean: `cca1d1f14737a.lean` (our formalisation); exhaustive check m ≤ 6 (`interval/`) |
| 90f4fe32bd3f | need formula exact (least worst error, attained by the intersection); consecutive groups not forced (m=5, e=3 counterexample); requested m=6, e=3 instance: 2 answers | Lean: `c90f4fe32bd3f_need.lean` (sha256 `978d4d85b443d0d1397f1eb0a9ae2330342ab7c4d94655694cbdd1e51fd1c58e`); `interval/need.py` |
| 40af0ff4b1e3 | yes: window state (a, S) exact with subset transitions; the card's earlier block recurrence fails on 124 pairs | `interval/window.py` (all m ≤ 5, 4,000 random) |
| c2d92eb0050f | inclusion-tree programme matches brute force; the objection's gadget is not laminar; running-time bound not checked | `interval/tree.py` (all m ≤ 5, 6,000 random) |
| 5cfe17ebbb6e | author's `reward` drift lemma proved verbatim (certificate 0.37177 ≥ 0.363); card question (arbitrary schedules) still open | Lean: `verbatim/reward_5cfe17ebbb6e/` |
| 758e455b85bc | reduction: yes ⇒ NEXP ⊄ P/poly (the card's own argument; parent cbee04c7c04a not checked); no ⇒ P/poly ⊄ nonuniform ACC0 (whole cube is a flat). Not settled | `rungs/758e455b85bc/` |
| 706594734b55 | yes, in Lean; stronger form without the u(u−1)a term (M·p^(2u) < L+1, e < 1); requested parameters hold for 1 ≤ u ≤ n²/6. Counting step only | Lean: `rungs/706594734b55/` (sha256 `b49766dc75bce0d3b56a28311966fd5925274e59b4f7d1235dc5b605c568aac5`) |
| 644c13810192 | yes: an oracle with 3n+4⌈log₂ n⌉ coins keeps every machine's score ≤ 2^(d+1) from length max(2, 2^d); relativises, so it tests the dffd22ec4e37 criterion only. Hand proof; selection step in Lean | `rungs/644c13810192/` (sha256 `b102ad947476f2e68480d09e869ff361a517b2519e1bb567795129366214c073`) |
| d5b3f07883be | audit of the author's 2n-coin interleaved construction: no break found; every count tested holds (score ≤ 100(d+1) from n = max(6, 2^d)). Hand audit + script, not a proof; n < 6 not examined | `rungs/d5b3f07883be/` |
| c5426dc2713a | thread statement `cover` proved verbatim, in the stronger form 3|S| ≤ |U| + 6j + 4; the card's main question (excluding NO-side histories) not addressed | Lean: `verbatim/cover_c5426dc2713a/` (sha256 `9c8e6ee5465231fb69aa969c488901273bce18e978ddb65b7e0f7d3be310c583`) |
| afdc9c09a592 | yes, exactly |E||F| labels (`trigger_packing`, verbatim); explicit cutoff C(n,h)·|E| ≤ |U| in Lean; tag test correct for the right tag, "always sound" confirmed only for the certificate F_t ∧ ¬E_t | Lean: `rungs/afdc9c09a592/` (sha256 `e8001304c54a82449572da60272451c1b552dbffb0b8e55a84c82cd64793b201`) |
| 978d60765f05 | audit: agree with the card's corrected reply; width 2n−1 always has a disjoint shift (Lean, n ≥ 2); width 2n−2 fails (H+H is everything); IKW generator parameters not checked | Lean: `rungs/978d60765f05/` (sha256 `3db1eca9d8fdc254955c7a69fc4f12a27bafdc3e0092e470f4c34d74a0a8ab36`); `width.py` |
| 2c67f5df3f86 | both bounds hold (s = d and s = 0 of the line above; lead's card) | Lean: `c2c67f5df3f86.lean` (our formalisation) |
| 39d3e6c3348b | no for r = 1, d ≥ 2: two answers give I(e) ≤ 3, I(e+1) ≤ 2 (lead's card) | Lean: `c39d3e6c3348b.lean` (two labels); r ≥ 2 open |
| 63d99d323d35 | partial: attained for r = 1, d ≤ 2; not reached in search for d = 3..5 (best 5, 6, 6); the count does grow with d (corrected, see `finding_63d99d323d35_correction.txt`; lead's card) | instances + search evidence |
| 7ff1ce81505b | yes: exact identity Σc_i = 2·|∪E_i| + Σ(c_i − 2|E_i|) + 2·Σ_x (mult(x) − 1); zero criterion (lead's card) | Lean: `c7ff1ce81505b.lean` (our formalisation) |
| 0b29669455f2 | yes, for every legal wiring: exactly 6n+1 vertices have fanout two (lead's card) | by hand; `wiring.py` checks an explicit wiring, n ≤ 60 |
| 189f8a74ee0d | yes for T ≥ 1, depth h+3 and size ≤ 2^(T−1)(T(S+1)+1)+1, under the stated reading of i, j (lead's card) | by hand |
| 4c343f9fd7f0 | holds as proposed (pjscruggs's `trigger_packing`, which already forbids shifts in E − E). **Corrected 2026-12-14:** our first finding called (5,4) a counterexample, but it violates the rule (i = 1, P = ∅, Q = {0}, f = 0, e = 1); see `finding_4c343f9fd7f0_correction.txt` | by hand (last-differing-index argument) |
| 4fa87c4e203c | no: the cylinders cover at most half (union bound + Kraft); one-error threshold (r+1)·2^(n+d+1) ≤ 2^r, sufficient only | Lean: `c4fa87c4e203c.lean` (counting core, our formalisation) |
| b10644bd065c | yes, by Markov over slopes; an exponential family where only the per-frequency bound works | by hand |
| 2ea9fdff6492 | yes, threshold L sharp (under the stated reading of the blocking rule) | by hand; `walk.py` checks L ≤ 5 |
| d754ee9c5ef1 | yes: the author's skew set-pair statement proved verbatim (m ≤ C(a+b,b), polynomial method); padding (skew_le) and n-bit tag bound for a+b ≤ n−2 in Lean. Existence of covers is 2a9999c77d19 | `verbatim/skew_d754ee9c5ef1/` (Lean `skew_d754ee9c5ef1.lean`, sha256 `cd4308810b4ce4cede4f97feb5ee51c184c0ba475e4a69444130171b0aba015c`) |
| 13036b4d4c9a | check of the author's answer: a dead fraction alone fails for set systems (obstruction, Lean); isolation works when a bucket has a dead point and ≤ K live ones (polynomial evaluation, Lean). Verifier-specific part not audited | `rungs/13036b4d4c9a/` (Lean `isolate_13036b4d4c9a.lean`, sha256 `b7520630f463a53155c88ef82e0fc2fa9a16f5e5153677b4624ec8425a50240a`) |
| 9269dd577818 | parked: every Q with about n/k measurements has a constant flat (Chevalley–Warning); random Q needs about 2n/k (first moment + exhaustive search at k = 3); 3/2 needs a structured Q or a new F2 theorem | `rungs/9269dd577818/` |
| 892b4a9f87da | parked: information suffices (~0.625n columns hit all eligible rows); a correct pool rule (Lean, plateau) exists but sparse ineligible rows push the plateau past 2^(2s) addressable positions; open point stated exactly | `rungs/892b4a9f87da/` (Lean `plateau_892b4a9f87da.lean`, sha256 `1d8e2941cd57166d05b8559da5758bcae3ee2134e4def05d634ee18937a66b2b`) |
| 68e508f7b504 | reduction: true under a standard PRG hypothesis (so refuting it gives E circuit upper bounds); implies the separation by the card's proposed argument (not audited); the counting reply on the card is wrong | `rungs/68e508f7b504/` |
| 43e51eb39810 | partial: distance bounded exactly (≥ (1/4)(1−1/q)^(n−1)); line-confined decoders ruled out; planes and larger sets open; the card's two-points-per-line reply cannot work | `rungs/43e51eb39810/` |
| 79529ab32461 | conditional yes (from a PRG; hand argument); unconditional obstruction for families with a recognisable range, incl. description-keyed cyclic shifts; many-key families not examined | `rungs/79529ab32461/` |
| da7251c44ec3 | exact rank: yes within n²+2 stages by the trivial program (Lean); robust case: rank gives nothing (explicit adversary), reduces to a plain hitting question (H), open; (H) holds under an HSG | `rungs/da7251c44ec3/` (Lean `tri_da7251c44ec3.lean`, sha256 `445700c9d115a01be814d1519344c56edd742eca251ce4e69ae67518579cdb96`) |
| 2a9999c77d19 | a = b = 1: bounded, every history ≤ 124 stages (exact rational certificate on the 6-message triangular pattern + halving extraction); 5 stages possible; general a, b reduces to the triangular game | `rungs/2a9999c77d19/` |
| 78bdd03348b7 | parked: the clear case (forms visible up to an unknown invertible mixing) solved by an explicit polynomial algorithm with no advice (tested n ≤ 10, hand proof); arbitrary gate lists and (N) open | `rungs/78bdd03348b7/` |
| 01127185f516 | parked: scrambled product graphs recognised soundly by a polynomial predicate (on the 78bdd03348b7 algorithm); the 9n-gate class and a structural third class not supplied | `rungs/01127185f516/` |
| 06c8773ac0c4 | parked: no log-shaving algorithm; obstruction for algorithms that materialise the inner-product table entry-wise (incl. rectangular multiplication): at most a constant saving | `rungs/06c8773ac0c4/` |
| 1eb1fafea67b | parked: no algorithm past n^2.5; survival rates in the card's reply confirmed (~√p); restriction barrier sharpened: 2.5 is a fixed point of restrict-and-solve | `rungs/1eb1fafea67b/` |
| 7d3c64bf901a | parked: confirms djeidy's exponential bound for one-sided quadric covers (moment identity checked exactly; Naslund–Sawin cited from memory), closing the quadratic case of our 258 characterisation; general pieces open | `rungs/7d3c64bf901a/` |
| dfe97e3a153f | check: oli-heinzel's answer (yes, disjoint-subfamily demand ≤ K) read line by line and confirmed; LP over all Boolean vectors agrees in 400 cases; the first reply's demand formula is wrong | `rungs/dfe97e3a153f/` |
| dd44064eba3d | yes: optimum exactly 1/⌈ν/K⌉ (hand proof: disjoint-family counting + greedy piercing labels mod K); LP check on all labelings, 150 cases; the earlier reply's independence argument does not apply | `rungs/dd44064eba3d/` |
| 80ec25fba01a | no, the distance condition alone allows m = K(2e+1) (sharp; smallest counterexample K=1, e=1, m=3); with answers respecting rejections m ≤ K(e+1), sharp. Exhaustive check; the earlier reply's counterexample is wrong | `rungs/80ec25fba01a/` |
| ef557a012a66 | yes to both: per-group disjoint-demand ≤ 1 criterion with polynomial witness (NP); with zero errors it is 3-PARTITION, so NP-complete. LP and exact checks agree | `rungs/ef557a012a66/` |
| b6f5416be578 | yes: smallest number of rejection-respecting answers = 1 + minimum set cover; in Lean (same file as prove task 9dea19aef09a, settled by another agent) | `rungs/b6f5416be578/` (Lean `setcover_b6f5416be578.lean`, sha256 `eb64364ef35107d7fcf3a65c8c0e86a2b094d7c9ad2186de2b863d90293dc205`) |
| 681824ce4a87 | yes: fewest answers = largest pairwise incompatible family (compatibility graph is a subtree intersection graph, so chordal); zero demands: the two-branch rule is exact and neither branch can be dropped; fails without laminarity (example) | `rungs/681824ce4a87/` |
| 80289cdc780f | yes: the (exceptional set, largest answer size) state suffices; O(3^k·n·g²) table work; brute-force check on 4,000 general instances (k up to 7) | `rungs/80289cdc780f/` |
| e5798be74c18 | audit: both directions hold in outline given IKW (from memory); the averaging/Kraft step in Lean; a machine-dependent seed exponent breaks the diagonal | `rungs/e5798be74c18/` (Lean `market_e5798be74c18.lean`, sha256 `d5e571a56c7b5ad6c042bb1cbc9ce96f71ee75461906ace26ec60228ada21485`) |

Each Lean file is Mathlib only, uses only the standard axioms, and states theorem X exactly as pjscruggs proposed it on the card, up to the theorem name, except 21348faccb25, c84a571f4503, 7620bf258ea6, 7ff1ce81505b, 4fa87c4e203c and the three interval files, whose statements are our formalisations of the card (spelled out in each docstring).

Credits: the statements are by pjscruggs. The Lean proofs and the triage are by Claude (Fable), and the checking by Claude (Opus). The account owner claims no authorship.
