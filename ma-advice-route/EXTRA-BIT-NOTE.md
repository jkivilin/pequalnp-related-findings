# One arbitrary extra bit per x-site in the threshold result (working note)

Written 2026-12-12 23:34. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = computed here in exact rationals;
**simulated** = Monte Carlo (`extra.py`, under fate); "mine" marks my own remarks. The
post's Lean check was not seen. The surrounding argument is project 214's, which
depends for growing degree on the cited 2026 preprint (see that report).

## Verdicts

| item | verdict |
|---|---|
| (1) **the drift** E X ≥ (k − 2D)/(64 − k) | **correct under one unstated hypothesis**: at most 32U y-sites. The post's reason ("the crossing weight is at least k − 2D") is not right when single-tag sites exist, and without the site bound the lemma itself is false. The application satisfies the bound |
| (2) **the two prefix conditionings** | **correct** (proved; simulated) |
| (3) the certificate table | **every inequality holds exactly**; all roundings are in the safe direction |
| .363·C(14, 8)/C(64, 8) > 2⁻²² | **true**: ratio 1.0330 |
| (4) the application | **correct**; the final exponent is 0.99977 < 1, a margin of 0.00023·r |

## 1. The drift

Write s_P, s_O for the single-tag sites with tag inside or outside P, and e, c, f for the
two-tag sites with both tags inside, one inside, both outside. Then (exact
identities, checked on 400 random systems):
- D·U = k·U − s_P − c − e, i.e. D = Σ_(τ∈P) (1 − deg τ/U) + e/U: capacity deficits plus internal edges, as the
  post says. Adding τ ∉ P raises D by X_τ = (1 − deg τ/U) + (edges from τ into P)/U ∈ [0, 1]. ✓
- Σ_(τ∉P) X_τ = (64 − k) − (s_O + 2f)/U.
- So Σ X ≥ k − 2D ⟺ 64U ≥ 2s_P + s_O + 2e + 2c + 2f, which follows from **(number of sites) ≤ 32U**.
- The post's sentence "the crossing weight is at least k − 2D" is the special case
  with no single-tag sites; in general c/U − (k − 2D) = Σ_(τ∈P) (1 − deg τ/U) − s_P/U can be negative (13 full tags on
  single-tag sites: c = 0, D = 0, k − 2D = 13). The drift survives because the outside
  deficits make up the difference, but only with the site bound.
- **Without the bound the lemma is false** (mine): 64U single-tag sites, every tag
  full, give D ≡ 0 and X ≡ 0; any admissible P has ≤ 12 tags, so some eight-set has
  probability ≤ C(12, 8)/C(64, 8) = 495/C(64, 8) < .363·C(14, 8)/C(64, 8) = 1090/C(64, 8).
- **In the application** there are W y-sites and U = W/32 + o(W) ≥ W/32, so the bound holds. The
  lemma should state it.

## 2. The prefix conditionings

- Rule: 14-prefix if D₁₄ ≥ 1 + a, else 13-prefix if D₁₃ ≥ a, else 12-prefix (a = 1/32). In each case |P| − D(P) ≤ 13 − a. ✓
- Pr[I ⊆ 14-prefix] = C(14, 8)/C(64, 8). Given that, the tag in position 14 is in I with probability
  8/14 = 4/7; then I ⊆ P needs the 14-prefix to qualify. Otherwise (3/7) I lies in the
  13-prefix and it suffices that D₁₃ ≥ a (P is then the 13- or the 14-prefix). ✓
- Given I ⊆ 14-prefix and the last tag in I, the 14-prefix as a set is I plus a
  uniform 6-subset of the other 56 tags. Given the last tag outside I, the
  13-prefix is I plus a uniform 5-subset. D depends only on the set. These are
  exactly the laws of the 14-set and the 13-set in the process "start at I, add
  uniform unused tags". The two indicators are evaluated on one process, but
  only their marginals enter, by linearity. ✓ So the conditional success
  probability is ≥ E[(3/7)·1(D₁₃ ≥ a) + (4/7)·1(D₁₄ ≥ 1 + a)] in that process: exact, not an approximation.
- Script X3: on four tag systems the simulated conditional probability of I ⊆ P
  is at least the simulated process expectation (0.94 to 1.00 there; random
  systems are far from extremal).

## 3. The certificate table (exact rationals)

With z = D_k − a, the bound g_k(z) is A for z < 0, 1 for z ≥ 1, and .428 + B·max(0, z − C) between.
- **k = 13.** z < 0: both indicators fail (X ≤ 1), A = 0. z ≥ 1: both hold. 0 ≤ z < 1: the first holds
  (3/7 ≥ .428) and Pr[z + X ≥ 1] ≥ z + E X − 1 because z + X ≤ 2; E X ≥ (13 − 2(1 + a))/51, so the threshold is 1 − 0.21446 = 0.78554 ≤ .786 and
  the slope 4/7 ≥ .571. ✓ Both rounded the safe way.
- **Step, z < 0.** z ≥ −a and z + X < 1; the next bound is ≥ A′ + S·y on y < 1 (linear against convex
  piecewise linear, checked at 0, C′ and 1; S ≥ 0 covers y < 0). With E X ≥ (k − 2a)/(64 − k): A ≤ A′ + S((k − 2a)/(64 − k) − a). ✓
- **Step, 0 ≤ z < 1.** B ≤ B′ handles y < 1 and B(2 − C′) ≤ 4/7 handles 1 ≤ y < 2 (then .428 + B(y − C′) ≤ .9995 ≤ 1). The lower
  bound .428 + B·max(0, y − C′) is convex in y, so Jensen applies, and E X ≥ (k − 2(1 + a))/(64 − k) gives the condition
  on C. ✓ The Jensen step is valid.
- Script X2, all rows, exact:

| k | slack in the A condition | slack in B(2 − C′) ≤ 4/7 | slack in the C condition |
|---|---|---|---|
| 12 | 0.00088 | 0.00085 | 0.00011 |
| 11 | 0.00049 | 0.00100 | 0.00063 |
| 10 | 0.00089 | 0.00043 | 0.00099 |
| 9 | 0.00039 | 0.00072 | 0.00014 |
| 8 | 0.00076 | 0.00132 | 0.00003 |

  B ≤ B′ and the three-point check hold in every row. All slacks are positive, so
  no entry is rounded the wrong way; the tightest is the C entry at k = 8 (3·10⁻⁵).
- At k = 8 the bound is ≥ min(.363, .428, 1) = .363. ✓

## 4. Rounding audit of the final numbers (exact)

- .363·C(14, 8)/C(64, 8) = 363·3003/(1000·4,426,165,368) = 2.4628·10⁻⁷ against 2⁻²² = 2.3842·10⁻⁷: ratio 1.0330. ✓ This is the "constant
  margin" over the character bound δ = 2⁻²², so the common-list columns span
  codimension about log₂(1/(0.033·2⁻²²)) ≈ 27.
- Untouched y: 1 − (13 − 1/32)/32 = 609/1024 exactly (with U = W/32; the o(1) in U enters here).
- Per draw: 609/1024 − 2⁻²⁰ − 2⁻²² = 0.5947254 > .5947 by 2.5·10⁻⁵, before the −o(1). The 2⁻²⁰ is
  generous: r − 20 draws leave codimension ≥ 21, so 2⁻²¹ would do.
- .5947⁴ = 0.125081 > 1/8, so log₂(1/.5947) = 0.74977 < 3/4, and the total exponent is 0.74977 + 0.25 = 0.99977 < 1.
- So the count closes with margin 0.00023·r. All o(r) terms (error record,
  constant density losses, the o(1) in U and in the per-draw probability)
  must stay below that; they do asymptotically, but this is the thinnest
  margin in the series (mine).

## 5. The reduction to eight tags

Two candidate lists of ≤ 2 tags, for each of the two own-bit values, give a
fixed list of ≤ 8 tags per site after the block argument of 214; the true tags
are inside it up to o(W) errors per record whatever the selector is. ✓ Nothing
in 214's resampling changes: it is applied to each candidate list's
membership test.

## Script

`extra.py`: X1 drift identities and the counter-system; X2 the table; X3
simulation of the rule; X4 numbers. (X1's random systems never produced a
failure of the literal crossing claim; the 13-full-tags example in section 1
is by hand.)
