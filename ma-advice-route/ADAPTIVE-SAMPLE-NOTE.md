# One ordered sample against adaptive classifiers (working note)

Written 2026-12-12 20:55. Nothing was posted. Status words: **proved** = argument re-derived here
(paper, not machine-checked); **exact** = run here with exact rational arithmetic
(`adaptive.py`, under fate; about 5 minutes); **light** = read through, found
consistent; "mine" marks my own remarks. The main statement is conditional on
NEXP ⊆ P/poly (the hypothesis of the statement checked, not a premise of ours) and
uses the joint-output laws of 20341559 as checked in project 164; the control for
arbitrary labels is unconditional. The hub task page was not fetched.

## Verdicts

| item | verdict |
|---|---|
| (1) the finite lemma | **correct** (proved; exact on 23 simulated runs with adaptive strategies) |
| (1) **the use of joint TV** | **legal** (proved): f times the indicator of a set of top-vector values is a [0, 1]-valued function of the joint outputs of the L top forecasts and f, which are L + 1 forecasts |
| (2) **the adaptive quantifiers** | **correct** (proved): the coupling depends only on the current top-L forecasts, and the bound on the integral holds for every forecast, whatever strategy chose it and however recently |
| (2) copies, K = O(n²), L, the weight ratio 2^(2j(1 − H₂(p))) | **correct** (proved; exact) |
| (3) the application, B^b ≤ 2 | **correct** given the laws of 20341559 (light) |
| (4) **the unconditional control** | **correct** (proved; mechanics exact). It is the known kind of bound for universal families: log₂ M ≥ m(1 − H₂(δ)) + log₂ log₂ N − O(1) |
| (5) the separation criterion | **correct** (proved) |

## 1. The finite lemma

- **Coupling.** In the fibre of a top-vector value with masses A, C the pair measure is
  P(x)·Q(y)/max(A, C): mass min(A, C), total 1 − TV(top vector) ≥ 1 − e; the x-marginal is P(x)·C/max(A, C) ≤ P(x), likewise
  for y. Dropping pairs that touch the at most 2(b − 1) used points removes ≤ 2(b − 1)·a. ✓
- **Top forecasts.** On a retained pair both points have the same top-vector value, so a
  top forecast multiplies its weight by 4τ(1 − τ) ≤ 1. ✓
- **Any forecast.** Its integral over a fibre is 4u(C − v)/max(A, C) ≤ (C + u − v)²/max(A, C). If u ≤ v this is ≤ C; otherwise
  expanding with C ≤ max and u − v ≤ A ≤ max gives ≤ C + 3(u − v). ✓ (Script M1: 20,000 rational cases.)
- **Joint TV.** Σ over fibres of (u − v)_+ = E_P[f·1_S] − E_Q[f·1_S] with S the set of top-vector values where u > v.
  The function f·1_S takes values in [0, 1] and depends only on the outputs of the L top
  forecasts and of f. So the difference is at most the total variation of those L + 1
  joint outputs, ≤ e. If f is itself a top forecast the same bound holds. ✓
- **Step.** The weighted multiplier has integral ≤ (1 + 3e)·W over a measure of mass
  ≥ 1 − e − 2(b − 1)a after discarding (discarding only lowers integrals), so some fresh pair
  multiplies the total by at most B. A weight outside the top L is ≤ W/(L + 1) and grows
  by at most 4; a top weight does not grow. ✓
- Script M2 (exact): random laws on 14 + 14 points, 12 forecasts with values in
  {0, 1/4, 1/2, 3/4, 1}, 10 strategies whose choice is an arbitrary function of the whole
  history, L = 3, 4 fresh pairs; 23 runs. At every step: coupling mass = 1 − TV;
  marginals dominated; top forecasts agree on retained pairs; every strategy's
  integral ≤ 1 + 3·(its joint TV); total and individual weight bounds. (The best pair
  often drives the total weight to 0 because forecasts take the values 0 and 1, so
  the final totals are far below the bound; the per-step inequalities are what is
  tested.)

## 2. Adaptive quantifiers

- The strategies are fixed in advance as functions of the history; the sequence is
  then built one pair at a time, knowing them. At step j every strategy's forecast
  is determined before the pair is chosen. ✓
- The coupling is built from the top-L forecasts only, yet the integral bound holds
  for every forecast f, because the only property used is the joint TV of (top
  vector, f). So a strategy that has just switched to a new program is covered. ✓
- What must be true of the laws: for every tuple of at most L + 1 admissible programs
  the joint outputs under P and Q are within e. That is a property of fixed laws and
  fixed programs, which is why the program run in a round must not read the history
  (a program with the history built in would not be short). The strategy may use
  the history to choose the program. ✓
- Copies: K = 2·Σ_(j≤b)(j + 1) = O(n²); initial weights sum to 1; for the copy with θ = p = E/(2j) the weight
  ratio after j pairs with E errors is 4^j·p^E·(1 − p)^(2j − E) = 2^(2j(1 − H₂(p))). ✓ (Script M4.) Since this
  exceeds 1 for p < 1/2, the bound 4B^(j−1)/(L + 1) ≤ 8/(L + 1) applies, and with L ≥ 8(m + 1)K·n^D it gives
  2j(1 − H₂(p)) ≤ l − D·log₂ n. The lemma holds at every step, so this holds on every prefix. ✓

## 3. Application (light)

With e ≤ 3/n² and a ≤ 2n⁻⁶ from the laws of 20341559 at a large enough exponent (to cover L + 1
programs): B^b ≈ exp(6/n) ≤ 2. ✓

## 4. The control for arbitrary labels

- P = Q = uniform on N keys, so every joint TV is 0 and each fibre has A = C. The coupling
  has mass 1; its diagonal has mass (number of nonempty fibres)/N ≤ 2^L/N; used keys cost
  2(b − 1)/N. So B = 1/(1 − 2^L/N − 2(b − 1)/N), and B^b = 1 + o(1) for L = ⌊log₂ N − 3·log₂ n⌋. ✓
- If some classifier makes E ≤ δ·m errors on the constructed balanced sample of m = 2b
  distinct keys, its weight is (1/M)·4^b·δ^E·(1 − δ)^(m − E) ≥ 2^(m(1 − H₂(δ)))/M, which exceeds 1/M, so it is
  ≤ 4B^(b−1)/(L + 1). Hence M ≥ (L + 1)·2^(m(1 − H₂(δ)))/(4B^(b−1)). At δ = 0 the weight is 2^m/M and the same
  bound follows. ✓
- So log₂ M ≥ m(1 − H₂(δ)) + log₂ log₂ N − O(1) = m(1 − H₂(δ)) + c·log₂ n − O(1). At δ = 0 this is the familiar
  2^m·log N order for families that separate every pair of disjoint b-sets, so the
  form is the expected one (mine).
- Script M3 (exact): N = 256 and 512 keys, L = 3, 4, b = 3, 4, M = 6 to 100 random
  classifiers, δ = 0, 1/6, 1/8: retained mass ≥ 1 − 2^L/N − 2(b − 1)/N at every step, and the weight
  bounds hold in all 48 runs. In none of these runs did a classifier fit the
  constructed sample, so the final inequality on M was not exercised numerically;
  it follows from the weight bounds by the algebra above.

## 5. The criterion

If programs of at most ⌊m(1 − H₂(δ)) + D·log₂ n⌋ bits classify every balanced m-sample with at most
δ·m errors infinitely often, for every c, then containment fails: under containment
the lower bound with D + 1 gives a sample on which any program with error p ≤ δ needs
at least m(1 − H₂(p)) + (D + 1)·log₂ n ≥ m(1 − H₂(δ)) + (D + 1)·log₂ n bits. ✓

## 6. Remark (mine)

The conditional bound and the unconditional control differ exactly in the
logarithmic term: D·log₂ n for arbitrary D under containment, c·log₂ n for arbitrary labels.
As the post says, a classifier for promised labels would have to avoid the
dependence on c; none is known.

## Script

`adaptive.py`: M1 fibre inequality; M2 the lemma as an algorithm; M3 the control;
M4 weight ratio.
