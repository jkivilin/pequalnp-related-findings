# SP364 done: Xiao's G_b in our chain, from explicit GUE hypotheses

The result is conditional on the stated GUE hypotheses; the proof system is our reading of
Section 2.2 of an unrefereed paper (Xiao, arXiv 2612.22450 v1).

## Files

| file | lines | contents | compile (fate, 12G) | axiom prints |
|---|---|---|---|---|
| `lean/Weighted.lean` | 5982 | 361 `TheoremBCor.lean` verbatim (5056 lines) + stage A | exit 0, 11.1 s | 78 (13 SP364), all standard |
| `lean/Gb.lean` | 6630 | `Weighted.lean` verbatim + stages B, C | exit 0, 17.0 s | 92 (27 SP364), all standard |
| `lean/GUEChain.lean` | 14367 | 363 `ChainTseitin.lean` verbatim (10134 lines) + stages A–F | exit 0, 25.7 s, 8.1 GB | 185 (74 SP364), all standard |

Logs in `logs/`, hashes in `lean/*.sha256`. Verbatim prefixes checked with `cmp` (361 sha256
`16a73dea…b2c9`, 363 sha256 `5dc60883…f9cc`, both printed in the marker line). No `sorry`,
`native_decide`, `axiom` or `opaque`. Standard means `[propext, Classical.choice, Quot.sound]` or
a subset. The earlier theorems in the verbatim parts are unchanged. Assembled by `tools/build.py` from
`scratch/{A..G}.body`.

## Main theorem (stage E) and HypGUE

```lean
def gueMeasure : Measure (Noise b) :=          -- Noise b = (Fin b → ℝ) × ({p : Fin b × Fin b // p.1 < p.2} → ℝ × ℝ)
  (Measure.pi fun _ : Fin b => gaussianReal 0 (b : ℝ≥0)⁻¹).prod
    (Measure.pi fun _ : UP b =>
      (gaussianReal 0 (2 * b : ℝ≥0)⁻¹).prod (gaussianReal 0 (2 * b : ℝ≥0)⁻¹))
def gueMat (ξ : Noise b) : Matrix (Fin b) (Fin b) ℂ := fun i j =>
  if h : i < j then ⟨(ξ.2 ⟨(i, j), h⟩).1, (ξ.2 ⟨(i, j), h⟩).2⟩
  else if h' : j < i then ⟨(ξ.2 ⟨(j, i), h'⟩).1, -(ξ.2 ⟨(j, i), h'⟩).2⟩
  else (ξ.1 i : ℂ)
def gueLaw : Measure (Matrix (Fin b) (Fin b) ℂ) := (gueMeasure b).map (gueMat b)

def SpecEv (b L : ℕ) (gap mu eps0 : ℝ) (K : ℕ) (A : Matrix (Fin b) (Fin b) ℂ) : Prop :=
  ∃ (v : Fin b → ℂ) (lam1 lam2 : ℝ), nsq v = 1 ∧ A.mulVec v = (lam1 : ℂ) • v ∧
    1 ≤ lam1 ∧ lam1 ≤ 4 ∧ (∀ x : Fin b → ℂ, -4 * nsq x ≤ qf A x) ∧
    (∀ x : Fin b → ℂ, qf A x ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2)) ∧
    gap ≤ lam1 - lam2 ∧
    (∀ J : Finset (Fin b), J.card ≤ 4 * L → mass J v ≤ mu) ∧
    (univ.filter (fun i => ‖v i‖ ^ 2 * (b : ℝ) < eps0 ^ 2)).card ≤ K

def HypGUE (L : ℕ) (gap mu eps0 : ℝ) (K : ℕ) (δS : ℝ) : Prop :=
  gueLaw b {A | ¬ SpecEv b L gap mu eps0 K A} ≤ ENNReal.ofReal δS

theorem gb_chain (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (b : ℕ) (hb : 2 ≤ b) (L : ℕ)
    {gap mu eps0 β h0 t0 δS δF : ℝ} {K : ℕ}
    (hGUE : HypGUE b L gap mu eps0 K δS) (hN : GbNum b q L gap mu eps0 K β h0 t0 δF)
    (hδS : 0 ≤ δS) (hδ : δS + δF ≤ 1 / 2)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (chg : Fin b × Fin b → ZMod q) {Fr : Type}
    (R : SP363.Refutation p (SP362.tseitin (Gb b) q (SP362B.toO (lexOrient b)) chg) Fr)
    (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    L < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d
```

`nsq x = Σ‖x i‖²`, `qf A x = (star x ⬝ᵥ A *ᵥ x).re`, `mass J v = Σ_{i∈J} ‖v i‖²`. `GbNum` is the
numeric side condition (explicit real inequalities in b, q, L, gap, mu, eps0, K, β, h0, t0, δF;
see NOTES.md). HypGUE mentions no graph, labeling or decoder.

## Final theorem (stage F): remaining hypotheses HypGap, HypHaar

```lean
theorem gb_chain_F2 (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (b : ℕ) (hb : 2 ≤ b) (L : ℕ)
    {gap mu eps0 β h0 t0 δG δF r1 r2 t1 t3 : ℝ} {K : ℕ}
    (hGap : HypGap b hb gap δG) (hHaar : HypHaar b hb)
    (hDN : DelocNum b L mu eps0 K r1 r2 t1 t3) (hN : GbNum b q L gap mu eps0 K β h0 t0 δF)
    (hδG : 0 ≤ δG)
    (hδ : topFail b + normFail b + δG + delocBound b r2 t1 t3 + δF ≤ 1 / 2)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (chg : Fin b × Fin b → ZMod q) {Fr : Type}
    (R : SP363.Refutation p (SP362.tseitin (Gb b) q (SP362B.toO (lexOrient b)) chg) Fr)
    (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    L < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d

def GapEv (hb : 2 ≤ b) (gap : ℝ) (A : Matrix (Fin b) (Fin b) ℂ) : Prop :=
  ∃ hA : A.IsHermitian, gap ≤ hA.eigenvalues₀ (kTop hb) - hA.eigenvalues₀ (kSnd hb)
def HypGap (hb : 2 ≤ b) (gap δG : ℝ) : Prop :=
  gueLaw b {A | ¬ GapEv hb gap A} ≤ ENNReal.ofReal δG
def HypHaar (hb : 2 ≤ b) : Prop :=
  AEMeasurable (topMod hb) (gueLaw b) ∧
  (gueLaw b).map (topMod hb) = (gaussMeasure (Fin b)).map (normMod b)
-- topMod: moduli of Mathlib's top eigenvector; gaussMeasure: 2b i.i.d. N(0, 1/2);
-- normMod x = |α_i| / ‖α‖ with α_i = x_inl i + x_inr i·I.

def DelocNum (b L : ℕ) (mu eps0 : ℝ) (K : ℕ) (r1 r2 t1 t3 : ℝ) : Prop :=
  0 < r1 ∧ 0 < r2 ∧ 0 ≤ t1 ∧ t1 < Real.exp (-r1 ^ 2) ∧ 0 ≤ t3 ∧ 0 ≤ eps0 ∧
  4 * L * r2 ^ 2 ≤ mu * (r1 ^ 2 * (Real.exp (-r1 ^ 2) - t1) * b) ∧
  (1 - Real.exp (-(eps0 * r2) ^ 2) + t3) * b ≤ K
def delocBound (b : ℕ) (r2 t1 t3 : ℝ) : ℝ :=
  Real.exp (-2 * b * t1 ^ 2) + b * Real.exp (-r2 ^ 2) + Real.exp (-2 * b * t3 ^ 2)
def normFail : ℝ := 2 * 121 ^ b * Real.exp (-((92 / 25) ^ 2 * b / 2))
def topFail (b : ℕ) : ℝ :=
  normFail b + 4 * Real.exp (-((b : ℝ) / 20000)) + 2 * (Real.exp ((b : ℝ) / 10) * (9 / 10) ^ (b - 2))
```

Discharged parts of HypGUE:
- **HypNorm proved**: `hypNorm_holds (b) (hb : 2 ≤ b) : HypNorm b hb (topFail b + normFail b)`
  (`NormEv`: `1 ≤ λ1` and every eigenvalue in `[-4, 4]`). `‖A‖ ≤ 4` via `bnd_prob` (net),
  `λ1 ≥ 1` via `hypTop_holds` (three-vector test, `conjL_preserving`, `splitL_preserving`, chi tail).
- **(5.3) proved from HypHaar**: `deloc_prob` (failure `delocBound` under `DelocNum`),
  `hypGUE_of : HypNorm → HypGap → HypHaar → deloc bound → HypGUE`.
- **Remaining**: `HypGap` (Xiao: Ramírez–Rider–Virág Theorem 1.1 and Proposition 3.5; or his
  Proposition B.1) and `HypHaar` (Xiao p. 10, unitary invariance of the top eigenspace).
- Intermediate: `gb_chain_F` (HypNorm, HypGap, HypHaar as hypotheses), unchanged by F2.

All four main theorems (`gb_chain`, `gb_chain_F`, `hypNorm_holds`, `gb_chain_F2`) print
`[propext, Classical.choice, Quot.sound]`.

## Stage G

q = 2 needs nothing new: every theorem takes `2 ≤ q ≤ 3`; for q = 2, ζ = −1 and the same complex
Gaussian matrix is used.

## Non-vacuity

With gap = b^{−3/4} and the `deloc_prob` parameters, `GbNum` is satisfiable from b ≈ 10^70
(L ≤ 227 for q = 2, ≤ 100 for q = 3), L ≈ 9·10^5 at b = 10^100; the conclusion is trivial for
L < 1800, so the theorem has content from about b = 10^80, provided HypGap holds with
δG ≲ 0.2 at that b and HypHaar holds. `topFail + normFail < 10^{−20}` for b ≥ 10^6.
Details in NOTES.md (`tools/nonvac.py`, `logs/nonvac_F.txt`).

## Time

Start 2026-12-18 19:14:38 +0200, end 2026-12-18 20:37:58 +0200 (83 min wall clock, compile of GUEChain.lean 25.7 s).

## Correction (second reader)

Finding 4 above understated the threshold. Since every refutation has at least b^2 lines, the theorem says something at depth 1 only from about b = 1e94 (q = 3) or 1e97 (q = 2), at depth 2 from about 1e126 or 1e130. See REVIEW.md.

## Posted and archived

Archived 2026-12-18 in pathfinding/sp364 (watermarked, recompiled, SHA256SUMS; second reader's scripts in scripts/). Hub note ba232d5f on 1e446bfdea06 (texts/note.txt).

Discussion #222732 posted 2026-12-18 (texts/discussion.md): summary of sp360-sp364.

Corrections 2026-12-19 (nightly review): #222732 body edited (original kept as texts/discussion.v1.md), comment 20531456; hub note 97f3788f on 1e446bfdea06 (texts/correction_1219.txt).

Corrections 2026-12-19 morning review: #222732 body updated, comment 20537597; hub note (texts/correction_0647.txt).
