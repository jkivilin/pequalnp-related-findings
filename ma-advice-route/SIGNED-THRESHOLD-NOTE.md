# One signed threshold per mask (working note)

Written 2026-12-12 16:40. Nothing was posted. Status words: **proved** = short argument re-derived here
(paper, not machine-checked); **exact** = computed here (`signed.py`, under fate); "mine"
marks my own remarks. NEXP ⊆ P/poly appears only as the hypothesis of the statement being
checked; no hardness hypothesis is used as a premise. The result rests on the
history-indexing induction of 20342625, which I checked in project 169 (logic only; the
witness layout is outlined, not specified).

## The directions

- **Claimed:** NEXP ⊆ P/poly ⟹ for every fixed ρ < 1, no machine with gℓ ≤ ρM (M = Θ(L) pairs) has,
  at large L, a tag meeting the one-high sample condition (≤ h/4 high errors, ≤ g/4 errors
  per low, at most h/g lows, sample-dependent decoders).
- **Contrapositive:** such a machine with a good tag at infinitely many L **would prove
  NEXP ⊄ P/poly**.
- **Unconditional upper bound:** polynomial evaluation meets the condition when gℓ ≥ 4(L + 1).
- So under containment the least budget gℓ is Θ(L): between ρL/K and 4(L + 1). One-way at this
  scale, as in 169: no converse is claimed and I see none.

## Verdicts

| item | verdict |
|---|---|
| (a) a(P) + a(Q) ≤ 2(1 − γ)δ at distance ≥ γM | **correct** (proved; exact on 3,000 instances) |
| (b) counting and the choice of P | **correct** (proved; exhaustive at M = 10, 12) |
| (c) the contradiction on certified blocks, \|a(P)\| < (1 − γ/2)δ | **correct** (proved) |
| (d) new gap exactly a(P); rounds; atoms; sizes | **correct** (proved) |
| (e) the consequence gℓ = Θ(L) under containment | **correct, given 169's induction** |

## 1. (a) The inequality

a(P) + a(Q) = (1/M)·Σ_j (2P_j − 1 + 2Q_j − 1)·Δ_j = (2/M)·Σ over the positions where P and Q agree of
(2P_j − 1)·Δ_j ≤ 2·(1 − dist/M)·δ ≤ 2(1 − γ)δ. ✓ (script G1, exact.)
- If a(P) ≥ (1 − γ/2)δ, estimates of a(P) are ≥ (1 − 3γ/4)δ ≥ (1 − γ)δ: the test is high.
- Then a(Q) ≤ (1 − 3γ/2)δ and its estimates are ≤ (1 − 5γ/4)δ < (1 − γ)δ: the test is low, for every
  such Q. (G1: 13/16 against 11/16 at γ = 1/4.) So one high circuit faces only low partners,
  which is what the sample condition needs.

## 2. (b) Counting

- In one block of g seeds a mask gets a label of gℓ ≤ ρM bits. Two masks with the same label
  and no partner at distance ≥ γM are within γM of each other, so the uncertified masks of
  one label lie in one ball of fewer than 2^(H₂(γ)M) points: at most 2^((ρ + H₂(γ))M) in all, an
  exponentially small fraction. ✓ (script G2: exhaustive at M = 10 and 12.)
- For a uniform P the expected fraction of blocks in which P is uncertified is that small
  fraction, and the same for its complement; by Markov both are certified on more than
  half of the blocks for most P. ✓ (G2: for every P in the small cases.)

## 3. (c) The contradiction

If a(P) ≥ (1 − γ/2)δ: one high circuit, one low partner per certified block (at most h/g
lows). In a certified block a high-correct seed decodes the common output to one, a false
positive of that block's low circuit; so at most g/4 seeds of the block are high-correct
and at least 3g/4 are high errors. More than h/(2g) certified blocks give more than
3h/8 > h/4 high errors. ✓ The same for the complement, whose value is −a(P). Hence
|a(P)| < (1 − γ/2)δ.

## 4. (d) The new pair

Orient pair j by P_j and take unions over all M positions: both sides have M times the old
size, and the gap is (1/M)·Σ (2P_j − 1)·Δ_j = a(P) exactly; the partners play no role. δ shrinks
by 1 − γ/2 per round: s = ⌈log(4r)/log(1/(1 − γ/2))⌉ = O(log n) rounds. All groups give the same
size, so no thinning: 2M^s atoms, powers of two. ✓ (script G3: s = 343 at n = 1000, γ = 1/8;
log₂ of the atom count 3.4·10⁵, inside the cutoff 10⁶. For small γ the cutoff needs s ≤ n,
i.e. n large compared with log n/γ.)
The estimator needs precision γδ/4 instead of δ/64: a constant factor in the number of
blocks; one test circuit per mask instead of 64.

## 5. (e) Consequence

With M the largest power of two ≤ L/K: under containment the sample condition fails for
gℓ ≤ ρL/K (script G3: 0.0047·L at ρ = 0.3, K = 64), and holds unconditionally for gℓ ≥ 4(L + 1) by
polynomial evaluation with ≤ (L + 1)/ℓ ≤ g/4 collisions per low and no high errors. ✓
The case h = g = 1 is the deterministic single-output statement of 20342625.

## Remark (mine)

Compared with 168/170: there the generic budget was about the description length while
the reduction could only use circuits with k ≪ n^c symbols, leaving a polynomial gap. At
the scale L = 2^n of 169 the test circuits carry M = Θ(L) free mask bits, so the gap closes
to a constant factor; the price is that the statement is one-way.

## Script

`signed.py`: G1 identity and margins; G2 counting; G3 counts and budgets.
