# SP380 literature and definitions (stage 1)

2026-12-20 12:13:39 UTC, Fable (AI model); not reviewed. T n = line n of side-project346_workdir/papers/
tr19-168/t.txt (CHOPRS, ECCC TR19-168 = arXiv 1911.08297). H n = papers/hs17/t.txt,
O n = papers/ops19/t.txt (both fetched today from LIPIcs, open access). Labels:
[cited] read at the line; [by hand]; [mem] from memory or a search snippet, NOT read.

## 1. Definitions [cited]
- Almost-formula (T 211-213): "An almost-formula is a circuit with a bounded number of
  gates of fan-out larger than 1. More precisely, a gamma-Almost-Formula[s] is a circuit
  containing at most s AND, OR, NOT gates of fan-in at most 2, and among such gates, at
  most gamma of them have fan-out larger than 1." Introduced there: "this class naturally
  interpolates between formulas and circuits" (T ~215). I found no earlier source for the
  name; OPS19 does not use it (grep of O: no "almost-formula", no "fanout").
- Principal formula (T 1252-1254): "Each gate G of F with fanout larger than 1 is computed
  by a formula with inputs being either the original inputs of F or gates of F with
  fanout larger than 1. We call any maximal formula of this form a principal formula of G."
- Size is the number of gates (not leaves); inputs may be read many times (as in a
  formula), only GATES are restricted in fan-out.

## 2. The frontier [cited]
| item | statement | where |
|---|---|---|
| C1 | MCSP[2^(n^(1/2))/10n, 2^(n^(1/2))] not in N^0.01-Almost-Formula[N^1.01] implies NP not in NC1 | T 203; Theorem 29, T 1232-1249 |
| C1, form of the circuits | size 2^(n+O(n^(1/2))); anticheckers y_i, f(y_i) are the only gates of fan-out > 1; 2^O(n^(1/2)) of them; a formula of size 2^O(n^(1/2)) on top | Theorem 29 and Lemma 27, T 1119-1126, 1232-1239 |
| C3 | PARITY not in n^eps-almost-Formula[n^(2-9 eps)], eps < 1 | Theorem 30, T 1255 |
| C4 | the MCSP problem not in De Morgan Formula[N^1.99] | T 209 (Hirahara-Santhanam 2017; OPS19) |
| C1_O | the problem has 2^O(n^(1/2))-almost formulas of size 2^(n+O(n^(1/2))) with oracles of fan-in 2^O(n^(1/2)) at the bottom of principal formulas | Theorem 46, T 1720-1723 |
| C3_O | Theorem 30 holds even with arbitrary oracles of fan-in < n^eps at the bottom of principal formulas | Theorem 46, T 1724-1727 |
The shared-gate count that Theorem 29's circuits need [by hand, per review]: the shared
gates are the anticheckers y_i (n bits each) and the bits f(y_i), so gamma >= (n+1) times
the number of anticheckers; Lemma 27's iteration runs until (1 - 1/4n)^i times the number
of circuits of size 2^(n^(1/2))/2n drops below 2n^2, i.e. about 4n ln(#circuits), about
2 sqrt(n) 2^sqrt(n) anticheckers. So gamma is about 2 n^1.5 2^sqrt(n). "N^o(1)" is NOT a
sufficient description of the target: gamma = 2^(n^0.4) is N^o(1) and useless. C1 as
printed (N^0.01 shared gates) is a stronger hypothesis than Theorem 29 needs. The
conclusion is NP not in NC1 (one-way).

## 3. The one known lower-bound technique for almost-formulas [cited]
Proof sketch of Theorem 30 (T 1258-1272): "Since there are only n^eps gates of fanout > 1,
we can replace these gates by appropriate constants and obtain formulas F_n of size
n^(2-8 eps) computing PARITY with probability >= 1/2 + 1/2^(n^eps). In more detail, each
formula F_n checks if the principal formulas compute the fixed constants. If this is the
case, then F_n outputs the output of the original almost-formula ... Otherwise, F_n
outputs a fixed constant ... As pointed out by Komargodski-Raz [KR13], each boolean
function f on n input bits can be approximated by a real polynomial of degree
O(t sqrt(L(f)) log n / log log n) up to a point-wise additive error of 2^(-t), and this can
be shown to imply that each formula of size o((n/t)^2 (log log n/log n)^2) computes PARITY
... with probability at most 1/2 + 1/2^(t+O(1)) ... Taking t = n^(2 eps) we get a
contradiction."
So [by hand, from the sketch]: gamma shared gates cost a factor 2^(-gamma) in ADVANTAGE:
  f in gamma-Almost-Formula[s]  ==>  under any distribution, some formula of size O(s)
  agrees with f with probability >= 1/2 + 2^(-gamma-1). (This always holds; it only
  contradicts a correlation bound when the distribution's bias is below 2^(-gamma-1).)
An almost-formula lower bound therefore follows from a formula CORRELATION bound with
advantage below 2^(-gamma). For parity the approximate-degree bound gives it.
The localization (Theorem 46) says this technique survives oracles; and the problem has
oracle almost-formulas of near-linear size, so this technique cannot reach C1 as is.

## 4. Known bounds that matter [cited where a line is given]
| what | bound | source | status here |
|---|---|---|---|
| MCSP[s] vs De Morgan formulas | N^(2-Omega(1)) for some size function, by "the pseudorandom generators of [20] against formulas" | H 183-186 (Theorem 2, informal), H 176-182; proof: expected-size shrinkage under pseudorandom restrictions (their Theorem 28, H 701) plus their Lemma 29 (H 761) [per review]; worst-case only, no correlation statement | [cited] statement; proof in hand, not read by me |
| MCSP[s] vs probabilistic formulas | n^(2-K/log log n)/s(n) | Chen-Jin-Williams STOC 2020 Thm 1.5 (379 STAGE4) | [cited in 379] |
| MCSP vs general circuits (magnification) | Gap-MCSP[2^(beta n)/cn, 2^(beta n)] not in Circuit[N^(1+eps)] implies NP not in P/poly | O 318-320 (Theorem 4) | [cited] |
| parity vs almost-formulas | n^(2-9 eps) with n^eps shared gates | T 1255 | [cited] |
| average-case formula bounds, general | Komargodski-Raz (ECCC TR12-062); Komargodski-Raz-Tal (ECCC TR13-058): an explicit function that formulas of size about n^(3-o(1)) compute with advantage only 2^(-n^Omega(1)); Tal, shrinkage with high probability | search snippet / memory | [mem], NOT read (ECCC in maintenance) |
| approximate degree of formulas | O(sqrt(L)) (Reichardt), used via [KR13] in Theorem 30 | T 1266-1268 as reported | [mem] for the original |
| zero-error average-case MCSP | Hirahara-Santhanam discuss the zero-error notion, not bounded-advantage | H 99-104 | [cited] for the notion only |
| circuits with few shared gates before CHOPRS | none found by one web search; nothing recalled | search | [mem]: absence of evidence only |

## 5. Why formula techniques meet shared gates badly [by hand unless cited]
- Random restrictions / shrinkage: shrinkage is for trees; a shared gate may feed many
  places and need not simplify. The only known way around is the one above: fix the
  gamma shared gates to constants and pay 2^(-gamma) in advantage. Then one needs
  shrinkage statements strong enough to give correlation 2^(-gamma), not just "the
  restricted formula is constant with probability 5/6".
- Nechiporuk (subfunction counting): after fixing the variables outside a block Y, a
  shared gate is still a function of Y, so the restricted circuit is not one of few
  formulas on Y. Guessing the gamma gate values keeps at least 2^(|Y|-gamma) of the 2^|Y|
  block assignments, which says nothing once gamma >= |Y| (about log n); and the
  surviving set depends on the restriction, so the count fails even for gamma < |Y|
  [corrected per review; my first version said "empty"].
- KRW / composition: [mem] no statement known to me for shared gates.
- Approximate degree: works (Theorem 30) because it is a statement about ALL formulas of
  a size, with exponentially small error; it is also why the result is for parity.

## 6. Limits
Read: CHOPRS Section 3.3 in full and Theorem 46's statement; HS17 abstract, introduction
statements; OPS19 Theorem 4 statement. Not read: any of the [mem] rows; the proofs of
HS17 and OPS19. Section 5 and the "advantage" lemma are my reading of a proof sketch.

## 7. Additions after the review (2026-12-20 12:22:33 UTC; items marked [per review] were not read by me)
| what | bound | source | status |
|---|---|---|---|
| MCSP vs formulas at near-maximal size parameter | N^3 / 2^O(log^(2/3) N), only for size parameter about N/log N; local generator with error 1/3 and seed about s^(1/3); not applicable at 2^sqrt(n) | Cheraghchi-Kabanets-Lu-Myrisiotis, ICALP 2019 | [per review] |
| MCSP vs probabilistic formulas read distributionally | Chen-Jin-Williams Thm 1.5 through Yao's principle: advantage 1/6 at most, the strongest statement in this regime; through Lemma A it gives gamma = 0 | 379 STAGE4 + review | [per review] |
| MCSP vs formulas over XOR leaves | MCSP not in FORMULA[n^1.99] composed with XOR | Kabanets-Koroth-Lu-Myrisiotis-Oliveira, arXiv 2002.08533 | [per review], relevant to locality |
| high-probability shrinkage | Komargodski-Raz-Tal: for truly random restrictions only | | [mem] |
| threshold circuits with bounded internal fan-out | a different model | arXiv 2612.00239 | [per review], unread |

## 8. Komargodski-Raz read (2026-12-20 15:11:23 UTC): replaces [mem] rows of Section 4
Source: Komargodski, Raz, "Average-Case Lower Bounds for Formula Size", STOC 2013, PDF
supplied by the user (papers/user-supplied/; K n = line n of kr13.txt there). Read: the
abstract, the introduction's related-work paragraphs and Theorems 1-2. Proofs not read.
| what | statement | where | status |
|---|---|---|---|
| average-case bound, De Morgan | "There exists an explicit function h ... such that for every deMorgan formula F of size at most O(n^2.499), it holds that Pr[F(x,y) = h(x,y)] <= 1/2 + 1/2^(n^Omega(1))" | Theorem 1, K 452-460 | [cited] |
| average-case bound, complete basis | the same for formulas of size O(n^1.999) over the complete basis | Theorem 2, K 467-470 | [cited] |
| approximate degree and parity (the step CHOPRS Theorem 30 uses) | every f can be approximated by a polynomial of degree O(t sqrt(L(f))) up to point-wise error 2^(-t); hence a formula has correlation at most 1/2 + 2^(-t+O(1)) with parity below a size of order (n/t)^2 | K 262-282 (the related-work paragraph; attributed there to quantum query results, references [1], [15]-[17]) | [cited] for the statement as reported by KR; originals not read |
| high-probability shrinkage elsewhere | Impagliazzo-Meka-Zuckerman: "shrinkage occurs with high probability ... Their proof, however, only shows that shrinkage occurs with probability polynomially close to 1"; pseudorandom generators "with seed of length O(s) for deMorgan formulas of size s^(3-o(1))" | K 210-218 | [cited] as reported by KR |
Effect on Sections 4-5 and on STAGE2: none of the conclusions change. The exponentially
small correlation bounds are for the explicit function h and for parity, with uniformly
random inputs; nothing here concerns MCSP. The Komargodski-Raz-Tal sharpening (to about
n^(3-o(1))) remains [mem].

## 9. Komargodski-Raz-Tal read (2026-12-20 15:25:35 UTC): the last [mem] row of Section 4 is now cited
Source: Komargodski, Raz, Tal, "Improved Average-Case Lower Bounds for DeMorgan Formula
Size", ECCC TR13-058 Revision 1 (FOCS 2013), PDF supplied by the user from the Wayback
Machine (papers/user-supplied/krt13-eccc-tr13-058r1.pdf; J n = line n of krt13.txt).
Read: abstract, Theorem 1.1, Remark 1.2 and the statement of Theorem 4.1. Proofs not read.
(My earlier "TR13-057" came from a search-result link and was wrong; it is TR13-058.)
| what | statement | where | status |
|---|---|---|---|
| average-case bound matching the worst case | "There is an explicit (computable in polynomial time) Boolean function h : {0,1}^6n -> {0,1} and a constant c >= 8 such that for any parameter r such that c log(n) <= r <= n^(1/3), any formula of size n^(3-o(1))/r^2 computes h correctly on a fraction of at most 1/2 + 2^(-Omega(r)) of the inputs." | Theorem 1.1, J 97-99 | [cited] |
| shrinkage with very high probability | shrinkage holds "with very high probability (where the restrictions are chosen from a certain distribution that takes into account the structure of the formula)", probability at least 1 - 2^(-n^Omega(1)); Theorem 4.1 for formulas of size at most n^c | abstract (J ~12-16), J 230-233, Theorem 4.1 at J 476-480 | [cited] |
| what kind of restrictions | "without additional requirements on the distribution, achieving this goal is pretty easy since it follows directly from [Has98]"; the framework needs a distribution defined by a process choosing variables step by step | Remark 1.2, J 233-240 | [cited] |
Effect on 380: none on the conclusions. It confirms the picture of STAGE2 Section 3: the
exponentially small correlation bounds are for a purpose-built explicit function under
uniform inputs, with restrictions adapted to the formula; they are not statements about
MCSP, and the cap of STAGE2 Section 5 applies to any such bound for MCSP in any case. The
size-against-advantage trade-off (n^(3-o(1))/r^2 against 2^(-Omega(r))) is the exact form
of what I had from memory.
