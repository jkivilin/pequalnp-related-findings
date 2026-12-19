import Mathlib

/-
  pathfinding/sp365/lean/TseitinGb.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_536f7510.
-/

/-!
# SP361: corollaries of Theorem B (q ≥ 3)

Header added in 361. Everything from the line after this header block down to the line
`-- ===== END OF VERBATIM COPY OF 360 DecoderQ.lean =====` is a verbatim copy of lines 2-3187
of side-project360_workdir/lean/DecoderQ.lean (sha256
ba3c25ddb524ca18ad75c141fc29878c0848de258661a390a2cc9c7e3db5d487), unchanged. The new material of
project 361 (Corollary B1, edge labelings, the final count form, sharper constants) is below that
line.
-/

/-!
# SP360, file 2: Theorem B of project 352 (q ≥ 3)

Lemma 0 for Hermitian matrices; the deterministic core of Theorem B; the decoder of (B1)-(B4)
with its equivariance; and the probability bound. Spectral facts are explicit hypotheses on one
matrix: nothing here is about random graphs.

The probabilistic steps are formalized here (Hoeffding count, Gaussian tails, the union bound
over codes, the small-ball bound, the arc bound for uniform angles, Fubini). The final statement
with no probabilistic hypothesis is `theoremB_uniform`; `theoremB_final` and `theoremB_smallball`
are the intermediate forms with the small-ball bound `hSB` and the arc bound `hARC` as hypotheses
for a general offset law `ν`. The constants differ from the by-hand bound (P): see the docstrings
of `complex_tail`, `CodeSet_card`, `small_ball_lin`, `arc_bound`.
-/

open Matrix Finset Complex

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace SP360C

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `|x|^2`. -/
def nsq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

/-- The Hermitian form `x^* A x` (its real part; it is real for Hermitian `A`). -/
def qf (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (star x ⬝ᵥ A.mulVec x).re

def del (J : Finset ι) (w : ι → ℂ) : ι → ℂ := fun i => if i ∈ J then 0 else w i

def keep (J : Finset ι) (w : ι → ℂ) : ι → ℂ := fun i => if i ∈ J then w i else 0

def mass (J : Finset ι) (w : ι → ℂ) : ℝ := ∑ i ∈ J, ‖w i‖ ^ 2

def small (M : ℕ) : Finset (Finset ι) := (univ : Finset ι).powerset.filter (fun J => J.card ≤ M)

theorem small_nonempty (M : ℕ) : (small (ι := ι) M).Nonempty := ⟨∅, by simp [small]⟩

theorem mem_small {M : ℕ} {J : Finset ι} : J ∈ small M ↔ J.card ≤ M := by simp [small]

def Phi (M : ℕ) (A : Matrix ι ι ℂ) (w : ι → ℂ) : ℝ :=
  (small M).inf' (small_nonempty M) (fun J => qf A (del J w))

theorem Phi_le {M : ℕ} (A : Matrix ι ι ℂ) (w : ι → ℂ) {J : Finset ι} (hJ : J.card ≤ M) :
    Phi M A w ≤ qf A (del J w) :=
  Finset.inf'_le _ (mem_small.2 hJ)

theorem le_Phi {M : ℕ} (A : Matrix ι ι ℂ) (w : ι → ℂ) (c : ℝ)
    (h : ∀ J : Finset ι, J.card ≤ M → c ≤ qf A (del J w)) : c ≤ Phi M A w := by
  unfold Phi
  rw [Finset.le_inf'_iff]
  intro J hJ
  exact h J (mem_small.1 hJ)

def IsMaximiser (M : ℕ) (A : Matrix ι ι ℂ) (w : ι → ℂ) : Prop :=
  nsq w = 1 ∧ ∀ u : ι → ℂ, nsq u = 1 → Phi M A u ≤ Phi M A w

/-! ### Elementary identities -/

theorem ip_self (x : ι → ℂ) : star x ⬝ᵥ x = ((nsq x : ℝ) : ℂ) := by
  unfold dotProduct nsq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.star_apply, RCLike.star_def, Complex.ofReal_pow]
  rw [Complex.conj_mul']

theorem nsq_nonneg (x : ι → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem mass_nonneg (J : Finset ι) (w : ι → ℂ) : 0 ≤ mass J w :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem del_eq_sub (J : Finset ι) (w : ι → ℂ) : del J w = w - keep J w := by
  funext i
  by_cases h : i ∈ J <;> simp [del, keep, h]

theorem del_smul (J : Finset ι) (c : ℂ) (w : ι → ℂ) : del J (c • w) = c • del J w := by
  funext i
  by_cases h : i ∈ J <;> simp [del, h]

theorem del_del (I J : Finset ι) (w : ι → ℂ) : del J (del I w) = del (I ∪ J) w := by
  funext i
  by_cases h1 : i ∈ I <;> by_cases h2 : i ∈ J <;> simp [del, h1, h2]

theorem del_vanish (J : Finset ι) (w : ι → ℂ) : ∀ i ∈ J, del J w i = 0 := by
  intro i hi; simp [del, hi]

theorem keep_ip (J : Finset ι) (w u : ι → ℂ) :
    star (keep J w) ⬝ᵥ u = ∑ i ∈ J, (starRingEnd ℂ) (w i) * u i := by
  unfold dotProduct keep
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ J)]
  have h1 : ∑ i ∈ univ.filter (fun i => i ∈ J),
      star (fun i => if i ∈ J then w i else 0) i * u i = ∑ i ∈ J, (starRingEnd ℂ) (w i) * u i := by
    have : univ.filter (fun i => i ∈ J) = J := by ext i; simp
    rw [this]
    exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  have h2 : ∑ i ∈ univ.filter (fun i => ¬ i ∈ J),
      star (fun i => if i ∈ J then w i else 0) i * u i = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_filter.1 hi).2])
  rw [h1, h2, add_zero]

theorem keep_ip_self (J : Finset ι) (w : ι → ℂ) : star (keep J w) ⬝ᵥ w = ((mass J w : ℝ) : ℂ) := by
  rw [keep_ip]; unfold mass
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.ofReal_pow, Complex.conj_mul']

theorem nsq_keep (J : Finset ι) (w : ι → ℂ) : nsq (keep J w) = mass J w := by
  unfold nsq mass keep
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ J)]
  have h1 : ∑ i ∈ univ.filter (fun i => i ∈ J), ‖(if i ∈ J then w i else 0)‖ ^ 2
      = ∑ i ∈ J, ‖w i‖ ^ 2 := by
    have : univ.filter (fun i => i ∈ J) = J := by ext i; simp
    rw [this]
    exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  have h2 : ∑ i ∈ univ.filter (fun i => ¬ i ∈ J), ‖(if i ∈ J then w i else 0)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_filter.1 hi).2])
  rw [h1, h2, add_zero]

theorem nsq_del (J : Finset ι) (w : ι → ℂ) : nsq (del J w) = nsq w - mass J w := by
  unfold nsq mass del
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ J)
    (f := fun i => ‖w i‖ ^ 2)]
  have h1 : ∑ i, ‖(if i ∈ J then (0 : ℂ) else w i)‖ ^ 2
      = ∑ i ∈ univ.filter (fun i => ¬ i ∈ J), ‖w i‖ ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => by by_cases h : i ∈ J <;> simp [h])
  have h2 : ∑ i ∈ univ.filter (fun i => i ∈ J), ‖w i‖ ^ 2 = ∑ i ∈ J, ‖w i‖ ^ 2 := by
    have : univ.filter (fun i => i ∈ J) = J := by ext i; simp
    rw [this]
  rw [h1, h2, add_comm]

theorem nsq_smul (c : ℂ) (w : ι → ℂ) : nsq (c • w) = ‖c‖ ^ 2 * nsq w := by
  unfold nsq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp [mul_pow])

theorem qf_smul (A : Matrix ι ι ℂ) (c : ℂ) (x : ι → ℂ) : qf A (c • x) = ‖c‖ ^ 2 * qf A x := by
  unfold qf
  rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  have : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]; exact Complex.conj_mul' c
  rw [this, Complex.re_ofReal_mul]

theorem herm_swap {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x y : ι → ℂ) :
    star x ⬝ᵥ A.mulVec y = star (star y ⬝ᵥ A.mulVec x) := by
  rw [star_dotProduct, star_mulVec, hA.eq, dotProduct_mulVec]

/-- If `A'` and `A` agree off `I × I` and `x` vanishes on `I`, the two forms agree on `x`. -/
theorem qf_agree {A A' : Matrix ι ι ℂ} {I : Finset ι}
    (hAA : ∀ i j, ¬ (i ∈ I ∧ j ∈ I) → A' i j = A i j) {x : ι → ℂ} (hx : ∀ i ∈ I, x i = 0) :
    qf A' x = qf A x := by
  unfold qf
  congr 1
  unfold dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ I
  · simp [hx i hi]
  · congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show A' i j * x j = A i j * x j
    rw [hAA i j (fun h => hi h.1)]

theorem Phi_smul (M : ℕ) (A : Matrix ι ι ℂ) (ω : ℂ) (hω : ‖ω‖ = 1) (w : ι → ℂ) :
    Phi M A (ω • w) = Phi M A w := by
  unfold Phi
  congr 1
  funext J
  rw [del_smul, qf_smul, hω]; ring

/-! ### Step 1 -/

theorem step1_del {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {v : ι → ℂ} {lam1 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : A.mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1) (hD : 0 ≤ Delta)
    (hlow : ∀ x : ι → ℂ, -Delta * nsq x ≤ qf A x)
    (K : Finset ι) (hK : mass K v ≤ mu) :
    lam1 - (2 * lam1 + Delta) * mu ≤ qf A (del K v) := by
  have hexp : qf A (del K v) = qf A v - 2 * (star (keep K v) ⬝ᵥ A.mulVec v).re
      + qf A (keep K v) := by
    rw [del_eq_sub]
    unfold qf
    simp only [mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re]
    rw [herm_swap hA v (keep K v)]
    simp only [RCLike.star_def, Complex.conj_re]
    ring
  have h1 : qf A v = lam1 := by
    unfold qf
    rw [hv, dotProduct_smul, ip_self, hv1]; simp
  have h2 : (star (keep K v) ⬝ᵥ A.mulVec v).re = lam1 * mass K v := by
    rw [hv, dotProduct_smul, keep_ip_self, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h3 := hlow (keep K v)
  rw [nsq_keep] at h3
  have hm := mass_nonneg K v
  rw [hexp, h1, h2]
  nlinarith

/-- The aligning phase of Lemma 0: the unit `ω` with `v^* (ω w)_{-I} ≥ 0`
(`conj z / |z|` for `z = v^* w_{-I}`, and `1` when `z = 0`). It depends only on `v`, `I`, `w`. -/
def alignPhase (v : ι → ℂ) (I : Finset ι) (w : ι → ℂ) : ℂ :=
  if star v ⬝ᵥ del I w = 0 then 1
  else (starRingEnd ℂ) (star v ⬝ᵥ del I w) / (‖star v ⬝ᵥ del I w‖ : ℂ)

theorem alignPhase_norm (v : ι → ℂ) (I : Finset ι) (w : ι → ℂ) : ‖alignPhase v I w‖ = 1 := by
  unfold alignPhase
  split_ifs with h
  · simp
  · have hzn : ‖star v ⬝ᵥ del I w‖ ≠ 0 := by simpa using h
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self hzn

/-- **Lemma 0 (Hermitian case), conclusion (i).** There is a unit scalar `ω` such that, with
`x = del I (ω w)`, the number `v^* x` is real and nonnegative and
`lam1 a + (lam1 - lam2) b ≤ E0`, where `a = mass I w`, `b = |x|^2 - |v^* x|^2`. -/
theorem lemma0 {A A' : Matrix ι ι ℂ} (hA : A.IsHermitian) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    {L : ℕ}
    (hv1 : nsq v = 1) (hv : A.mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1) (hD : 0 ≤ Delta)
    (hlow : ∀ x : ι → ℂ, -Delta * nsq x ≤ qf A x)
    (hgap : ∀ x : ι → ℂ, qf A x ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2
      + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hmu : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    (hE : (2 * lam1 + Delta) * mu < lam1)
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, ¬ (i ∈ I ∧ j ∈ I) → A' i j = A i j)
    {w : ι → ℂ} (hw : IsMaximiser (2 * L) A' w) :
    ∃ ω : ℂ, ω = alignPhase v I w ∧ ‖ω‖ = 1 ∧
      star v ⬝ᵥ del I (ω • w) = ((‖star v ⬝ᵥ del I (ω • w)‖ : ℝ) : ℂ) ∧
      lam1 * mass I w + (lam1 - lam2) *
        (nsq (del I (ω • w)) - ‖star v ⬝ᵥ del I (ω • w)‖ ^ 2)
        ≤ (2 * lam1 + Delta) * mu := by
  classical
  obtain ⟨hw1, hwmax⟩ := hw
  have hmu0 : 0 ≤ mu := le_trans (mass_nonneg ∅ v) (hmu ∅ (by simp))
  have hmu1 : mu < 1 := by nlinarith
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_1
  have hIc : I.card ≤ 4 * L := by omega
  have hmI : mass I v ≤ mu := hmu I hIc
  set c2 : ℝ := nsq (del I v) with hc2
  have hc2eq : c2 = 1 - mass I v := by rw [hc2, nsq_del, hv1]
  have hc2pos : 0 < c2 := by rw [hc2eq]; linarith
  have hc2le : c2 ≤ 1 := by rw [hc2eq]; linarith [mass_nonneg I v]
  set s : ℝ := Real.sqrt c2 with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hc2pos
  have hs2 : s ^ 2 = c2 := Real.sq_sqrt hc2pos.le
  set u : ι → ℂ := ((s⁻¹ : ℝ) : ℂ) • del I v with hu
  have hnorm_s : ‖((s⁻¹ : ℝ) : ℂ)‖ ^ 2 = c2⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, hs2]
  have hu1 : nsq u = 1 := by
    rw [hu, nsq_smul, hnorm_s, ← hc2]
    field_simp
  have hPhiu : lam1 - (2 * lam1 + Delta) * mu ≤ Phi (2 * L) A' u := by
    apply le_Phi
    intro J hJ
    have hcard : (I ∪ J).card ≤ 4 * L := by
      have := Finset.card_union_le I J; omega
    have hdel : del J u = ((s⁻¹ : ℝ) : ℂ) • del (I ∪ J) v := by rw [hu, del_smul, del_del]
    have hvan : ∀ i ∈ I, del J u i = 0 := by
      intro i hi
      rw [hdel]
      simp [del, hi]
    rw [qf_agree hAA hvan, hdel, qf_smul, hnorm_s]
    have hbase := step1_del hA hv1 hv hlam hD hlow (I ∪ J) (hmu _ hcard)
    have hpos : 0 < lam1 - (2 * lam1 + Delta) * mu := by linarith
    have hge1 : 1 ≤ c2⁻¹ := by
      rw [one_le_inv₀ hc2pos]; exact hc2le
    nlinarith
  have hPhiw : lam1 - (2 * lam1 + Delta) * mu ≤ Phi (2 * L) A' w := le_trans hPhiu (hwmax u hu1)
  -- the bound holds for every unit ω
  have key : ∀ ω : ℂ, ‖ω‖ = 1 →
      lam1 * mass I w + (lam1 - lam2) *
        (nsq (del I (ω • w)) - ‖star v ⬝ᵥ del I (ω • w)‖ ^ 2)
        ≤ (2 * lam1 + Delta) * mu := by
    intro ω hω
    have hPhiω : Phi (2 * L) A' (ω • w) = Phi (2 * L) A' w := Phi_smul _ _ ω hω w
    have h1 : Phi (2 * L) A' (ω • w) ≤ qf A' (del I (ω • w)) := Phi_le A' _ hI
    rw [qf_agree hAA (del_vanish I _)] at h1
    have h2 := hgap (del I (ω • w))
    have hnorm : nsq (del I (ω • w)) = 1 - mass I w := by
      rw [del_smul, nsq_smul, hω, nsq_del, hw1]; ring
    rw [hnorm] at h2 ⊢
    nlinarith
  -- choose the phase
  set z : ℂ := star v ⬝ᵥ del I w with hz
  by_cases hz0 : z = 0
  · refine ⟨1, by unfold alignPhase; rw [← hz, if_pos hz0], by simp, ?_, key 1 (by simp)⟩
    rw [one_smul, ← hz, hz0]; simp
  · have hzn : ‖z‖ ≠ 0 := by simpa using hz0
    set ω : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ) with hωdef
    have hω : ‖ω‖ = 1 := by
      rw [hωdef, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self hzn
    refine ⟨ω, by unfold alignPhase; rw [← hz, if_neg hz0], hω, ?_, key ω hω⟩
    have hval : star v ⬝ᵥ del I (ω • w) = ((‖z‖ : ℝ) : ℂ) := by
      rw [del_smul, dotProduct_smul, ← hz, smul_eq_mul, hωdef, div_mul_eq_mul_div,
        Complex.conj_mul']
      have hzc : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hzn
      field_simp
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_norm]

/-! ### Distance to the top eigenvector (Lemma 0 (ii)) and counting -/

theorem nsq_eq_ip_re (x : ι → ℂ) : nsq x = (star x ⬝ᵥ x).re := by
  rw [ip_self, Complex.ofReal_re]

private theorem wm__gh_jkivilin_536f7510_1 : True := trivial

theorem cs (v x : ι → ℂ) : ‖star v ⬝ᵥ x‖ ^ 2 ≤ nsq v * nsq x := by
  have h1 : ‖star v ⬝ᵥ x‖ ≤ ∑ i, ‖v i‖ * ‖x i‖ := by
    unfold dotProduct
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun i _ => by simp)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun i => ‖v i‖) (fun i => ‖x i‖)
  have h0 : 0 ≤ ‖star v ⬝ᵥ x‖ := norm_nonneg _
  have h3 : ‖star v ⬝ᵥ x‖ ^ 2 ≤ (∑ i, ‖v i‖ * ‖x i‖) ^ 2 := by
    apply pow_le_pow_left₀ h0 h1
  exact le_trans h3 h2

theorem nsq_sub (x v : ι → ℂ) :
    nsq (x - v) = nsq x + nsq v - 2 * (star v ⬝ᵥ x).re := by
  rw [nsq_eq_ip_re, nsq_eq_ip_re x, nsq_eq_ip_re v]
  simp only [star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re]
  have : (star x ⬝ᵥ v).re = (star v ⬝ᵥ x).re := by
    rw [star_dotProduct]; simp
  rw [this]; ring

/-- Lemma 0 (ii), first half: `|x - v|^2 ≤ a + 2 b` when `v^* x` is real and nonnegative. -/
theorem dist_bound {v x : ι → ℂ} {a : ℝ} (hv1 : nsq v = 1) (hx : nsq x = 1 - a) (ha : 0 ≤ a)
    (hp : star v ⬝ᵥ x = ((‖star v ⬝ᵥ x‖ : ℝ) : ℂ)) :
    nsq (x - v) ≤ a + 2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2) := by
  have hcs := cs v x
  rw [hv1, hx] at hcs
  have hre : (star v ⬝ᵥ x).re = ‖star v ⬝ᵥ x‖ := by
    conv_lhs => rw [hp]
    exact Complex.ofReal_re _
  rw [nsq_sub, hv1, hx, hre]
  have h0 : 0 ≤ ‖star v ⬝ᵥ x‖ := norm_nonneg _
  have hp1 : ‖star v ⬝ᵥ x‖ ≤ 1 := by nlinarith
  nlinarith

theorem far_count (x v : ι → ℂ) (S : Finset ι) (θ N : ℝ) (hN : 0 ≤ N)
    (hS : ∀ i ∈ S, θ ≤ ‖x i - v i‖ ^ 2 * N) :
    (S.card : ℝ) * θ ≤ N * nsq (x - v) := by
  have h1 : (S.card : ℝ) * θ = ∑ _i ∈ S, θ := by simp
  have h2 : ∑ _i ∈ S, θ ≤ ∑ i ∈ S, N * ‖(x - v) i‖ ^ 2 := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have := hS i hi
    simp only [Pi.sub_apply]; linarith
  have h3 : ∑ i ∈ S, N * ‖(x - v) i‖ ^ 2 ≤ N * nsq (x - v) := by
    unfold nsq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => mul_nonneg hN (sq_nonneg _))
  linarith

/-- The hypotheses (C1), (C2) of Theorem B on the matrix `A` with top eigenvector `v`. -/
structure Spectral (A : Matrix ι ι ℂ) (v : ι → ℂ) (lam1 lam2 Delta mu : ℝ) (L : ℕ) : Prop where
  herm : A.IsHermitian
  unit : nsq v = 1
  eig : A.mulVec v = (lam1 : ℂ) • v
  pos : 0 < lam1
  gap : lam2 < lam1
  deg : 0 ≤ Delta
  low : ∀ x : ι → ℂ, -Delta * nsq x ≤ qf A x
  top : ∀ x : ι → ℂ, qf A x ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2)
  flat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu
  small : (2 * lam1 + Delta) * mu < lam1

/-- Lemma 0 with conclusion (ii) in counting form: a unit `ω` such that the coordinates off `I`
where `ω w` is far from `v` (relative to a threshold `θ` on `|v_i|^2 n`... see statement) are few.
`r` is the relative distance (`sin (β/2)` in Theorem B). -/
theorem lemma0_count {A A' : Matrix ι ι ℂ} {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ} {L : ℕ}
    (S : Spectral A v lam1 lam2 Delta mu L) {ρ eps0 r : ℝ} (hρ1 : 1 ≤ ρ * lam1)
    (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, ¬ (i ∈ I ∧ j ∈ I) → A' i j = A i j)
    {w : ι → ℂ} (hw : IsMaximiser (2 * L) A' w) :
    ∃ ω : ℂ, ω = alignPhase v I w ∧ ‖ω‖ = 1 ∧
      star v ⬝ᵥ del I (ω • w) = ((‖star v ⬝ᵥ del I (ω • w)‖ : ℝ) : ℂ) ∧
      ((univ.filter (fun i => i ∉ I ∧ eps0 ^ 2 ≤ ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) ∧
          ‖v i‖ * r ≤ ‖ω * w i - v i‖)).card : ℝ) * (eps0 ^ 2 * r ^ 2)
        ≤ (Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu)) := by
  obtain ⟨ω, hωeq, hω, hreal, hbound⟩ :=
    lemma0 S.herm S.unit S.eig S.pos S.deg S.low S.top S.flat S.small hI hAA hw
  refine ⟨ω, hωeq, hω, hreal, ?_⟩
  set x := del I (ω • w) with hx
  have ha : 0 ≤ mass I w := mass_nonneg I w
  have hnorm : nsq x = 1 - mass I w := by
    rw [hx, del_smul, nsq_smul, hω, nsq_del, hw.1]; ring
  have hd := dist_bound S.unit hnorm ha hreal
  have hb : 0 ≤ nsq x - ‖star v ⬝ᵥ x‖ ^ 2 := by
    have := cs v x; rw [S.unit] at this; linarith
  have hdist : nsq (x - v) ≤ ρ * ((2 * lam1 + Delta) * mu) := by
    have h1 : mass I w + 2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2)
        ≤ ρ * (lam1 * mass I w + (lam1 - lam2) * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2)) := by
      nlinarith [mul_nonneg ha (sub_nonneg.2 hρ1), mul_nonneg hb (sub_nonneg.2 hρ2)]
    have h2 := mul_le_mul_of_nonneg_left hbound hρ
    linarith
  have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hfc := far_count x v (univ.filter (fun i => i ∉ I ∧
      eps0 ^ 2 ≤ ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) ∧ ‖v i‖ * r ≤ ‖ω * w i - v i‖))
      (eps0 ^ 2 * r ^ 2) (Fintype.card ι : ℝ) hN (by
        intro i hi
        obtain ⟨hiI, hth, hs⟩ := (Finset.mem_filter.1 hi).2
        have hxi : x i = ω * w i := by simp [hx, del, hiI]
        rw [hxi]
        have h1 : (‖v i‖ * r) ^ 2 ≤ ‖ω * w i - v i‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hr) hs 2
        have h2 : eps0 ^ 2 * r ^ 2 ≤ ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) * r ^ 2 :=
          mul_le_mul_of_nonneg_right hth (sq_nonneg r)
        nlinarith [mul_le_mul_of_nonneg_right h1 hN])
  exact le_trans hfc (mul_le_mul_of_nonneg_left hdist hN)

/-! ### Lemma 0 (iii): the whole aligned maximiser is close to `v` -/

theorem keep_ip_norm (J : Finset ι) (v w : ι → ℂ) :
    ‖star (keep J v) ⬝ᵥ w‖ ^ 2 ≤ mass J v * mass J w := by
  rw [keep_ip]
  have h1 : ‖∑ i ∈ J, (starRingEnd ℂ) (v i) * w i‖ ≤ ∑ i ∈ J, ‖v i‖ * ‖w i‖ := by
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun i _ => by simp)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq J (fun i => ‖v i‖) (fun i => ‖w i‖)
  have h3 : ‖∑ i ∈ J, (starRingEnd ℂ) (v i) * w i‖ ^ 2 ≤ (∑ i ∈ J, ‖v i‖ * ‖w i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact le_trans h3 h2

theorem ip_split (J : Finset ι) (v w : ι → ℂ) :
    star v ⬝ᵥ w = star v ⬝ᵥ del J w + star (keep J v) ⬝ᵥ w := by
  unfold dotProduct del keep
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : i ∈ J <;> simp [h]

/-- **Lemma 0 (iii).** With `ω` as in `lemma0`:
`|ω w - v|^2 ≤ 2 (a + b) + 2 sqrt(mu a)`, where `a = mass I w`, `b = |x|^2 - |v^* x|^2`. -/
theorem dist_whole {v w : ι → ℂ} {ω : ℂ} {mu : ℝ} {I : Finset ι} (hv1 : nsq v = 1)
    (hw1 : nsq w = 1) (hω : ‖ω‖ = 1) (hmI : mass I v ≤ mu)
    (hp : star v ⬝ᵥ del I (ω • w) = ((‖star v ⬝ᵥ del I (ω • w)‖ : ℝ) : ℂ)) :
    nsq (ω • w - v) ≤ 2 * (mass I w + (nsq (del I (ω • w)) - ‖star v ⬝ᵥ del I (ω • w)‖ ^ 2))
      + 2 * Real.sqrt (mu * mass I w) := by
  set x := del I (ω • w) with hx
  set a := mass I w with ha
  have ha0 : 0 ≤ a := mass_nonneg I w
  have hnw : nsq (ω • w) = 1 := by rw [nsq_smul, hω, hw1]; ring
  have hmassω : mass I (ω • w) = a := by
    unfold mass
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, hω, one_mul]
  have hnx : nsq x = 1 - a := by rw [hx, nsq_del, hnw, hmassω]
  have hre : (star v ⬝ᵥ x).re = ‖star v ⬝ᵥ x‖ := by
    conv_lhs => rw [hp]
    exact Complex.ofReal_re _
  have hcs := cs v x
  rw [hv1, hnx] at hcs
  have ht0 : 0 ≤ ‖star v ⬝ᵥ x‖ := norm_nonneg _
  have ht1 : ‖star v ⬝ᵥ x‖ ≤ 1 := by nlinarith
  have hcross : ‖star (keep I v) ⬝ᵥ (ω • w)‖ ≤ Real.sqrt (mu * a) := by
    have h := keep_ip_norm I v (ω • w)
    rw [hmassω] at h
    have h2 : ‖star (keep I v) ⬝ᵥ (ω • w)‖ ^ 2 ≤ mu * a :=
      le_trans h (mul_le_mul_of_nonneg_right hmI ha0)
    exact Real.le_sqrt_of_sq_le h2
  have hsplit := ip_split I v (ω • w)
  have hre2 : (star v ⬝ᵥ (ω • w)).re ≥ ‖star v ⬝ᵥ x‖ - Real.sqrt (mu * a) := by
    rw [hsplit, Complex.add_re, ← hx, hre]
    have := (abs_le.1 (Complex.abs_re_le_norm (star (keep I v) ⬝ᵥ (ω • w)))).1
    linarith
  rw [nsq_sub, hnw, hv1, hnx]
  nlinarith

/-- **Lemma 0 (iii) in terms of `E0`.** For the explicit aligning phase:
`|ω w - v|^2 ≤ 2 ρ' E0 + 2 sqrt(mu E0 / lam1)` whenever `1 ≤ ρ' lam1` and `1 ≤ ρ' (lam1 - lam2)`. -/
theorem aligned_close {A A' : Matrix ι ι ℂ} {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ} {L : ℕ}
    (S : Spectral A v lam1 lam2 Delta mu L) {ρ' : ℝ} (hρ1 : 1 ≤ ρ' * lam1)
    (hρ2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ : 0 ≤ ρ')
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, ¬ (i ∈ I ∧ j ∈ I) → A' i j = A i j)
    {w : ι → ℂ} (hw : IsMaximiser (2 * L) A' w) :
    nsq (alignPhase v I w • w - v)
      ≤ 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) := by
  obtain ⟨ω, hωeq, hω, hreal, hbound⟩ :=
    lemma0 S.herm S.unit S.eig S.pos S.deg S.low S.top S.flat S.small hI hAA hw
  rw [← hωeq]
  set E0 := (2 * lam1 + Delta) * mu with hE0
  have hmI : mass I v ≤ mu := S.flat I (by omega)
  have hd := dist_whole S.unit hw.1 hω hmI hreal
  set a := mass I w with ha
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_2
  set b := nsq (del I (ω • w)) - ‖star v ⬝ᵥ del I (ω • w)‖ ^ 2 with hb
  have ha0 : 0 ≤ a := mass_nonneg I w
  have hnx : nsq (del I (ω • w)) = 1 - a := by
    rw [del_smul, nsq_smul, hω, nsq_del, hw.1]; ring
  have hb0 : 0 ≤ b := by
    have := cs v (del I (ω • w)); rw [S.unit] at this; rw [hb]; linarith
  have hg : 0 < lam1 - lam2 := by linarith [S.gap]
  have hmu0 : 0 ≤ mu := le_trans (mass_nonneg ∅ v) (S.flat ∅ (by simp))
  have hab : a + b ≤ ρ' * E0 := by
    have h1 : a + b ≤ ρ' * (lam1 * a + (lam1 - lam2) * b) := by
      nlinarith [mul_nonneg ha0 (sub_nonneg.2 hρ1), mul_nonneg hb0 (sub_nonneg.2 hρ2)]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hbound hρ)
  have ha1 : a ≤ E0 / lam1 := by
    rw [le_div_iff₀ S.pos]
    nlinarith [mul_nonneg hg.le hb0]
  have hsqrt : Real.sqrt (mu * a) ≤ Real.sqrt (mu * (E0 / lam1)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha1 hmu0)
  linarith

/-! ### Arguments of nearby complex numbers -/

/-- A point within distance `sin δ` of `1` has argument of absolute value below `δ`. -/
theorem arg_near_one {u : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi / 2)
    (h : ‖u - 1‖ < Real.sin δ) : u ≠ 0 ∧ |Complex.arg u| < δ := by
  have hs1 : Real.sin δ ≤ 1 := Real.sin_le_one δ
  have hspos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hre : |(u - 1).re| ≤ ‖u - 1‖ := Complex.abs_re_le_norm _
  have hre' : 0 < u.re := by
    have := (abs_le.1 hre).1
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  have hu0 : u ≠ 0 := fun h0 => by rw [h0] at hre'; simp at hre'
  refine ⟨hu0, ?_⟩
  have hnpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rw [Complex.arg_of_re_nonneg hre'.le]
  -- im^2 ≤ |u - 1|^2 |u|^2
  have hsq1 : ‖u - 1‖ ^ 2 = (u.re - 1) ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hkey : u.im ^ 2 ≤ ‖u - 1‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [hsq1, hsq2]; nlinarith [sq_nonneg (u.re * (u.re - 1) + u.im ^ 2)]
  have hlt : ‖u - 1‖ ^ 2 < Real.sin δ ^ 2 := by
    have := norm_nonneg (u - 1); nlinarith
  have hratio : (u.im / ‖u‖) ^ 2 < Real.sin δ ^ 2 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖u‖, pow_pos hnpos 2]
  have habs : |u.im / ‖u‖| < Real.sin δ := by
    have := abs_lt_of_sq_lt_sq hratio hspos.le
    simpa using this
  obtain ⟨hlo, hhi⟩ := abs_lt.1 habs
  rw [abs_lt]
  constructor
  · have : Real.arcsin (-Real.sin δ) < Real.arcsin (u.im / ‖u‖) :=
      Real.arcsin_lt_arcsin (by linarith) hlo (by linarith)
    rw [Real.arcsin_neg, Real.arcsin_sin (by linarith [Real.pi_pos]) hδ] at this
    exact this
  · have : Real.arcsin (u.im / ‖u‖) < Real.arcsin (Real.sin δ) :=
      Real.arcsin_lt_arcsin (by linarith) hhi hs1
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hδ] at this
    exact this

/-- If `x` is within `|z| sin δ` of `z ≠ 0`, then `x ≠ 0` and `|arg (x / z)| < δ`. -/
theorem arg_close {x z : ℂ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi / 2) (hz : z ≠ 0)
    (h : ‖x - z‖ < ‖z‖ * Real.sin δ) : x ≠ 0 ∧ |Complex.arg (x / z)| < δ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : ‖x / z - 1‖ < Real.sin δ := by
    have : x / z - 1 = (x - z) / z := by field_simp
    rw [this, norm_div, div_lt_iff₀ hzn]; linarith
  obtain ⟨hne, harg⟩ := arg_near_one hδ0 hδ h1
  refine ⟨fun hx => hne (by rw [hx]; simp), harg⟩

/-! ### Sectors and the deterministic core of Theorem B -/

/-- `zeta = exp(2 pi i / q)`. -/
def zeta (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

private theorem wm__gh_jkivilin_536f7510_2 : True := trivial

theorem zeta_ne_zero (q : ℕ) : zeta q ≠ 0 := Complex.exp_ne_zero _

/-- Three factors whose arguments add up inside the sector. -/
theorem arg_mul3 {a p r : ℂ} {A B C : ℝ} (ha : a ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0)
    (hA : |Complex.arg a| ≤ A) (hB : |Complex.arg p| ≤ B) (hC : |Complex.arg r| < C)
    (hsum : A + B + C ≤ Real.pi) :
    |Complex.arg (a * p * r)| < A + B + C := by
  have hA' := abs_le.1 hA
  have hB' := abs_le.1 hB
  have hC' := abs_lt.1 hC
  have hC0 : 0 < C := lt_of_le_of_lt (abs_nonneg _) hC
  have h1 : Complex.arg (a * p) = Complex.arg a + Complex.arg p := by
    apply Complex.arg_mul ha hp
    constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2]
  have h2 : Complex.arg (a * p * r) = Complex.arg (a * p) + Complex.arg r := by
    apply Complex.arg_mul (mul_ne_zero ha hp) hr
    rw [h1]
    constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2, hC'.1, hC'.2]
  rw [h2, h1, abs_lt]
  constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2, hC'.1, hC'.2]

open Classical in
/-- **Theorem B, deterministic core.** `w0`, `w'` are maximisers for `A` and for a matrix `A'`
that agrees with `A` off `I × I`. `what0`, `what'` are the decoder's phase-fixed vectors, `e i`
the fixed offsets `exp(i θ_i)`, `γ v` the phase-fixed top eigenvector, `R` any rounding rule that
returns `k` strictly inside sector `k`.
Hypotheses that the probabilistic part of Theorem B must supply (not formalized here):
`hph'`, `hph0` (Step 3: for the aligned multiple `ω w` of the maximiser, `ω = alignPhase`, the
phase-fixed vector is `zeta^j p γ (ω w)` with `|arg p| ≤ β/2`), and the count of boundary coordinates inside `hcond`.
Conclusion: the rounded labels of `what'` and `what0` differ by one constant outside at most
`n/20` coordinates. -/
theorem theoremB_core {q : ℕ} (hq : 3 ≤ q) {A A' : Matrix ι ι ℂ} {v : ι → ℂ}
    {lam1 lam2 Delta mu : ℝ} {L : ℕ} (S : Spectral A v lam1 lam2 Delta mu L)
    {ρ eps0 β : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ)
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q)
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, ¬ (i ∈ I ∧ j ∈ I) → A' i j = A i j)
    {w0 w' : ι → ℂ} (hw0 : IsMaximiser (2 * L) A w0) (hw' : IsMaximiser (2 * L) A' w')
    (e : ι → ℂ) (he : ∀ i, e i ≠ 0) (γ : ℂ) (hγ : γ ≠ 0) (what0 what' : ι → ℂ)
    (hph' : ∃ (j : ℕ) (p : ℂ), p ≠ 0 ∧ |Complex.arg p| ≤ β / 2 ∧
        ∀ i, what' i = zeta q ^ j * p * (γ * (alignPhase v I w' * w' i)))
    (hph0 : ∃ (j : ℕ) (p : ℂ), p ≠ 0 ∧ |Complex.arg p| ≤ β / 2 ∧
        ∀ i, what0 i = zeta q ^ j * p * (γ * (alignPhase v ∅ w0 * w0 i)))
    (Bnd : Finset ι)
    (hBnd : ∀ i, i ∉ Bnd → ∃ k : ℕ,
      |Complex.arg (e i * (γ * v i) * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (Bnd.card : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20) :
    ∃ t : ZMod q,
      ((univ.filter (fun i => ¬ ∃ k k' : ℕ,
          (e i * what0 i ≠ 0 ∧ |Complex.arg (e i * what0 i * (zeta q)⁻¹ ^ k)| < Real.pi / q) ∧
          (e i * what' i ≠ 0 ∧ |Complex.arg (e i * what' i * (zeta q)⁻¹ ^ k')| < Real.pi / q) ∧
          ((k' : ℕ) : ZMod q) - ((k : ℕ) : ZMod q) = t)).card : ℝ)
        ≤ (Fintype.card ι : ℝ) / 20 := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hpiq : Real.pi / q ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hq3
  have hβ2 : β / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  set r : ℝ := Real.sin (β / 2) with hr
  have hrpos : 0 < r := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨ω', hω'eq, hω', hal', hc'⟩ :=
    lemma0_count S hρ1 hρ2 hρ hrpos.le (eps0 := eps0) hI hAA hw'
  obtain ⟨ω0, hω0eq, hω0, hal0, hc0⟩ := lemma0_count S hρ1 hρ2 hρ hrpos.le (eps0 := eps0)
    (I := ∅) (by simp) (fun i j _ => rfl) hw0
  obtain ⟨j', p', hp', harg', hwhat'⟩ := hph'
  obtain ⟨j0, p0, hp0, harg0, hwhat0⟩ := hph0
  rw [← hω'eq] at hwhat'
  rw [← hω0eq] at hwhat0
  have he2 : 0 < eps0 ^ 2 * r ^ 2 := by positivity
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set E : ℝ := N * (ρ * ((2 * lam1 + Delta) * mu)) with hE
  set Sm := univ.filter (fun i => ‖v i‖ ^ 2 * N < eps0 ^ 2) with hSm
  set D' := univ.filter (fun i => i ∉ I ∧ eps0 ^ 2 ≤ ‖v i‖ ^ 2 * N ∧
    ‖v i‖ * r ≤ ‖ω' * w' i - v i‖) with hD'
  set D0 := univ.filter (fun i => i ∉ (∅ : Finset ι) ∧ eps0 ^ 2 ≤ ‖v i‖ ^ 2 * N ∧
    ‖v i‖ * r ≤ ‖ω0 * w0 i - v i‖) with hD0
  have hD'c : (D'.card : ℝ) ≤ E / (eps0 ^ 2 * r ^ 2) := by rw [le_div_iff₀ he2]; exact hc'
  have hD0c : (D0.card : ℝ) ≤ E / (eps0 ^ 2 * r ^ 2) := by rw [le_div_iff₀ he2]; exact hc0
  refine ⟨((j' : ℕ) : ZMod q) - ((j0 : ℕ) : ZMod q), ?_⟩
  -- one coordinate: rounding of a phase-fixed vector
  have round_one : ∀ (ω : ℂ) (w what : ι → ℂ) (j : ℕ) (p : ℂ), p ≠ 0 →
      |Complex.arg p| ≤ β / 2 → (∀ i, what i = zeta q ^ j * p * (γ * (ω * w i))) →
      ∀ (i : ι) (k : ℕ), v i ≠ 0 →
        |Complex.arg (e i * (γ * v i) * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β →
        ‖ω * w i - v i‖ < ‖v i‖ * r →
        e i * what i ≠ 0 ∧ |Complex.arg (e i * what i * (zeta q)⁻¹ ^ (k + j))| < Real.pi / q := by
    intro ω w what j p hp harg hwhat i k hvi hint hclose
    obtain ⟨hx, hargx⟩ := arg_close (by linarith) hβ2 hvi hclose
    have hz := zeta_ne_zero q
    have hfac : e i * what i * (zeta q)⁻¹ ^ (k + j)
        = (e i * (γ * v i) * (zeta q)⁻¹ ^ k) * p * (ω * w i / v i) := by
      rw [hwhat i, pow_add, inv_pow, inv_pow]
      field_simp
    have hne1 : e i * (γ * v i) * (zeta q)⁻¹ ^ k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (he i) (mul_ne_zero hγ hvi)) (pow_ne_zero _ (inv_ne_zero hz))
    have hne3 : ω * w i / v i ≠ 0 := div_ne_zero hx hvi
    have h3 := arg_mul3 hne1 hp hne3 hint harg hargx (by linarith [Real.pi_pos])
    have hwne : e i * what i ≠ 0 := by
      intro h0
      have : e i * what i * (zeta q)⁻¹ ^ (k + j) = 0 := by rw [h0]; simp
      rw [hfac] at this
      exact (mul_ne_zero (mul_ne_zero hne1 hp) hne3) this
    refine ⟨hwne, ?_⟩
    rw [hfac]
    have : Real.pi / q - β + β / 2 + β / 2 = Real.pi / q := by ring
    linarith
  have hsub : univ.filter (fun i => ¬ ∃ k k' : ℕ,
      (e i * what0 i ≠ 0 ∧ |Complex.arg (e i * what0 i * (zeta q)⁻¹ ^ k)| < Real.pi / q) ∧
      (e i * what' i ≠ 0 ∧ |Complex.arg (e i * what' i * (zeta q)⁻¹ ^ k')| < Real.pi / q) ∧
      ((k' : ℕ) : ZMod q) - ((k : ℕ) : ZMod q) = ((j' : ℕ) : ZMod q) - ((j0 : ℕ) : ZMod q)) ⊆ Sm ∪ Bnd ∪ I ∪ D' ∪ D0 := by
    intro i hi
    have hbad := (Finset.mem_filter.1 hi).2
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨hSmi, hBi⟩, hIi⟩, hD'i⟩, hD0i⟩ := hnot
    have hbig : eps0 ^ 2 ≤ ‖v i‖ ^ 2 * N := by
      by_contra h
      exact hSmi (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h⟩)
    have hvi : v i ≠ 0 := by
      intro h0
      rw [h0] at hbig
      simp at hbig
      nlinarith [pow_pos heps 2]
    obtain ⟨k, hk⟩ := hBnd i hBi
    have h1 : ‖ω' * w' i - v i‖ < ‖v i‖ * r := by
      by_contra h
      exact hD'i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hIi, hbig, not_lt.1 h⟩)
    have h2 : ‖ω0 * w0 i - v i‖ < ‖v i‖ * r := by
      by_contra h
      exact hD0i (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, hbig, not_lt.1 h⟩)
    apply hbad
    refine ⟨k + j0, k + j', round_one ω0 w0 what0 j0 p0 hp0 harg0 hwhat0 i k hvi hk h2,
      round_one ω' w' what' j' p' hp' harg' hwhat' i k hvi hk h1, ?_⟩
    push_cast; ring
  have hcard : ((univ.filter (fun i => ¬ ∃ k k' : ℕ,
      (e i * what0 i ≠ 0 ∧ |Complex.arg (e i * what0 i * (zeta q)⁻¹ ^ k)| < Real.pi / q) ∧
      (e i * what' i ≠ 0 ∧ |Complex.arg (e i * what' i * (zeta q)⁻¹ ^ k')| < Real.pi / q) ∧
      ((k' : ℕ) : ZMod q) - ((k : ℕ) : ZMod q) = ((j' : ℕ) : ZMod q) - ((j0 : ℕ) : ZMod q))).card : ℝ)
      ≤ (Sm.card : ℝ) + (Bnd.card : ℝ) + (I.card : ℝ) + (D'.card : ℝ) + (D0.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Sm ∪ Bnd ∪ I ∪ D') D0
    have h3 := Finset.card_union_le (Sm ∪ Bnd ∪ I) D'
    have h4 := Finset.card_union_le (Sm ∪ Bnd) I
    have h5 := Finset.card_union_le Sm Bnd
    have : (univ.filter (fun i => ¬ ∃ k k' : ℕ,
        (e i * what0 i ≠ 0 ∧ |Complex.arg (e i * what0 i * (zeta q)⁻¹ ^ k)| < Real.pi / q) ∧
        (e i * what' i ≠ 0 ∧ |Complex.arg (e i * what' i * (zeta q)⁻¹ ^ k')| < Real.pi / q) ∧
        ((k' : ℕ) : ZMod q) - ((k : ℕ) : ZMod q) = ((j' : ℕ) : ZMod q) - ((j0 : ℕ) : ZMod q))).card
        ≤ Sm.card + Bnd.card + I.card + D'.card + D0.card := by omega
    exact_mod_cast this
  have hIr : (I.card : ℝ) ≤ 2 * L := by exact_mod_cast hI
  have : 2 * (E / (eps0 ^ 2 * r ^ 2)) = E / (eps0 ^ 2 * r ^ 2) + E / (eps0 ^ 2 * r ^ 2) := by ring
  linarith

/-! ### Step 3 of Theorem B: the global phase -/

/-- **Step 3.** `hv = H(v)` and `hw = H(w~)` are the values of the phase functional on the top
eigenvector and on the aligned maximiser; `γ`, `γa` are the unit scalars with `γ^q H(v) > 0` and
`γa^q H(w~) > 0`. If `|H(w~) - H(v)| < |H(v)| sin(q β / 2)`, then `γa = zeta^j p γ` for some `j`
and some `p` with `|arg p| ≤ β/2`. -/
theorem phase_step {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q)
    {hv hw γ γa : ℂ} {a b : ℝ} (hγ : ‖γ‖ = 1) (hγa : ‖γa‖ = 1)
    (ha : 0 < a) (hb : 0 < b) (hva : γ ^ q * hv = (a : ℂ)) (hwb : γa ^ q * hw = (b : ℂ))
    (hclose : ‖hw - hv‖ < ‖hv‖ * Real.sin (q * β / 2)) :
    ∃ (j : ℕ) (p : ℂ), p ≠ 0 ∧ |Complex.arg p| ≤ β / 2 ∧ γa = zeta q ^ j * p * γ := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0 : q ≠ 0 := by omega
  have hqβ : (q : ℝ) * β ≤ Real.pi := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_3
    have := mul_le_mul_of_nonneg_left hβ hqpos.le
    rwa [mul_div_cancel₀ _ hqpos.ne'] at this
  have hγ0 : γ ≠ 0 := fun h => by rw [h] at hγ; simp at hγ
  have hγa0 : γa ≠ 0 := fun h => by rw [h] at hγa; simp at hγa
  have hv0 : hv ≠ 0 := by
    intro h; rw [h] at hva; simp at hva; exact ha.ne' (by exact_mod_cast hva.symm)
  obtain ⟨hw0, hargu⟩ := arg_close (δ := q * β / 2) (by positivity) (by linarith) hv0 hclose
  set u : ℂ := hw / hv with hu
  have hu0 : u ≠ 0 := div_ne_zero hw0 hv0
  -- the ratio of the q-th powers
  have hratio : (γa / γ) ^ q = ((b / a : ℝ) : ℂ) * u⁻¹ := by
    have h1 : γ ^ q = (a : ℂ) / hv := by rw [← hva]; field_simp
    have h2 : γa ^ q = (b : ℂ) / hw := by rw [← hwb]; field_simp
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [div_pow, h1, h2, hu]
    push_cast
    field_simp
  set ψ : ℝ := -Complex.arg u with hψ
  have hargψ : Complex.arg ((γa / γ) ^ q) = ψ := by
    rw [hratio, Complex.arg_real_mul _ (div_pos hb ha), Complex.arg_inv]
    have : Complex.arg u ≠ Real.pi := by
      intro h; rw [h] at hargu
      have := abs_lt.1 hargu
      linarith [Real.pi_pos]
    simp only [this, ↓reduceIte]
    exact hψ.symm
  have hψabs : |ψ| < q * β / 2 := by rw [hψ, abs_neg]; exact hargu
  have hnorm1 : ‖(γa / γ) ^ q‖ = 1 := by rw [norm_pow, norm_div, hγ, hγa]; simp
  have hexp : (γa / γ) ^ q = Complex.exp (ψ * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I ((γa / γ) ^ q)
    rw [hnorm1, hargψ] at this
    simpa using this.symm
  set r0 : ℂ := Complex.exp ((ψ / q : ℝ) * Complex.I) with hr0
  have hr0q : r0 ^ q = Complex.exp (ψ * Complex.I) := by
    rw [hr0, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hr0ne : r0 ≠ 0 := Complex.exp_ne_zero _
  have hone : (γa / (γ * r0)) ^ q = 1 := by
    have : γa / (γ * r0) = (γa / γ) / r0 := by field_simp
    rw [this, div_pow, hexp, hr0q]
    exact div_self (Complex.exp_ne_zero _)
  have hprim : IsPrimitiveRoot (zeta q) q := by
    unfold zeta
    exact Complex.isPrimitiveRoot_exp q hq0
  have : NeZero q := ⟨hq0⟩
  obtain ⟨j, _, hj⟩ := hprim.eq_pow_of_pow_eq_one hone
  refine ⟨j, r0, hr0ne, ?_, ?_⟩
  · have hψq : |ψ / q| < β / 2 := by
      rw [abs_div, abs_of_pos hqpos, div_lt_iff₀ hqpos]; linarith
    have hin := abs_lt.1 hψq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hβpi : β ≤ Real.pi := by nlinarith
    have hmem : ψ / q ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [hin.1], by linarith [hin.2, Real.pi_pos]⟩
    rw [hr0, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2 hmem]
    exact hψq.le
  · rw [hj]; field_simp

/-! ### Theorem B on a graph: q-phase labelings, the Hermitian matrix `A(c)`, goodness -/

section GraphQ

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q]

private theorem wm__gh_jkivilin_536f7510_3 : True := trivial

theorem zeta_pow_q : zeta q ^ q = 1 := by
  unfold zeta
  exact (Complex.isPrimitiveRoot_exp q (NeZero.ne q)).pow_eq_one

theorem zeta_pow_mod (n : ℕ) : zeta q ^ (n % q) = zeta q ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n q, pow_add, pow_mul, zeta_pow_q, one_pow, mul_one]

/-- `zeta^k` for `k` in `Z/q`. -/
def zp (k : ZMod q) : ℂ := zeta q ^ k.val

theorem zp_add (a b : ZMod q) : zp q (a + b) = zp q a * zp q b := by
  unfold zp
  rw [ZMod.val_add, zeta_pow_mod, pow_add]

theorem zp_zero : zp q 0 = 1 := by simp [zp]

theorem zp_ne_zero (a : ZMod q) : zp q a ≠ 0 := pow_ne_zero _ (zeta_ne_zero q)

theorem zp_neg_mul (a : ZMod q) : zp q (-a) * zp q a = 1 := by
  rw [← zp_add, neg_add_cancel, zp_zero]

theorem norm_zeta : ‖zeta q‖ = 1 := by
  unfold zeta
  have : (2 * Real.pi * Complex.I / q : ℂ) = ((2 * Real.pi / q : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_zp (a : ZMod q) : ‖zp q a‖ = 1 := by
  unfold zp; rw [norm_pow, norm_zeta, one_pow]

theorem zp_neg (a : ZMod q) : zp q (-a) = (starRingEnd ℂ) (zp q a) := by
  have h1 := zp_neg_mul q a
  have h2 : (starRingEnd ℂ) (zp q a) * zp q a = 1 := by
    rw [Complex.conj_mul', norm_zp]; simp
  exact mul_right_cancel₀ (zp_ne_zero q a) (h1.trans h2.symm)

/-- A q-phase labeling: an antisymmetric function on ordered pairs; the value at `(i, j)` is the
label of the edge `{i, j}` oriented from `i` to `j`. -/
abbrev QLab (ι : Type) (q : ℕ) := ι → ι → ZMod q

def Anti (c : QLab ι q) : Prop := ∀ i j, c j i = -c i j

/-- The Hermitian matrix `A(c)`: `zeta^(c_e)` on the edge `e` in its orientation. -/
def phaseAdj (c : QLab ι q) : Matrix ι ι ℂ :=
  fun i j => if G.Adj i j then zp q (c i j) else 0

theorem phaseAdj_herm {c : QLab ι q} (hc : Anti q c) : (phaseAdj G q c).IsHermitian := by
  ext i j
  show star (phaseAdj G q c j i) = phaseAdj G q c i j
  unfold phaseAdj
  by_cases h : G.Adj i j
  · simp only [h, h.symm, ite_true]
    rw [hc i j, zp_neg]; simp
  · have h' : ¬ G.Adj j i := fun hh => h hh.symm
    simp only [h, h', ite_false]; simp

def addL (c a : QLab ι q) : QLab ι q := fun i j => c i j + a i j

/-- The endpoints of the support of `a`. -/
def endsQ (a : QLab ι q) : Finset ι := by
  classical exact univ.filter (fun i => ∃ j, G.Adj i j ∧ a i j ≠ 0)

/-- The edges on which `a` is nonzero. -/
def suppQ (a : QLab ι q) : Finset (Sym2 ι) := by
  classical exact G.edgeFinset.filter (fun e => ∃ i j, s(i, j) = e ∧ G.Adj i j ∧ a i j ≠ 0)

def pairSet : Sym2 ι → Finset ι :=
  Sym2.lift ⟨fun i j => {i, j}, fun i j => Finset.pair_comm i j⟩

theorem pairSet_card (e : Sym2 ι) : (pairSet e).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ i j => exact Finset.card_le_two

theorem endsQ_card (a : QLab ι q) : (endsQ G q a).card ≤ 2 * (suppQ G q a).card := by
  classical
  have hsub : endsQ G q a ⊆ (suppQ G q a).biUnion pairSet := by
    intro i hi
    unfold endsQ at hi
    obtain ⟨j, hadj, ha⟩ := (Finset.mem_filter.1 hi).2
    refine Finset.mem_biUnion.2 ⟨s(i, j), ?_, ?_⟩
    · unfold suppQ
      exact Finset.mem_filter.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using hadj,
        i, j, rfl, hadj, ha⟩
    · simp [pairSet]
  calc (endsQ G q a).card ≤ ((suppQ G q a).biUnion pairSet).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ suppQ G q a, (pairSet e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ suppQ G q a, 2 := Finset.sum_le_sum (fun e _ => pairSet_card e)
    _ = 2 * (suppQ G q a).card := by simp [mul_comm]

theorem phaseAdj_agree (c : QLab ι q) {a : QLab ι q} (ha : Anti q a) (i j : ι)
    (h : ¬ (i ∈ endsQ G q a ∧ j ∈ endsQ G q a)) :
    phaseAdj G q (addL q c a) i j = phaseAdj G q c i j := by
  classical
  unfold phaseAdj
  by_cases hadj : G.Adj i j
  · simp only [hadj, ite_true]
    by_cases h0 : a i j = 0
    · simp [addL, h0]
    · exfalso
      apply h
      unfold endsQ
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hadj, h0⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hadj.symm, ?_⟩⟩
      rw [ha i j]; simpa using h0
  · simp [hadj]

/-- `J_q(z) = |z| exp(i q arg z)`, written as `|z| (z/|z|)^q`; `J_q(0) = 0`. -/
def Jq (z : ℂ) : ℂ := (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ^ q

/-- The phase functional `H(w) = ∑ α_i J_q(w_i)`. -/
def H (α : ι → ℂ) (w : ι → ℂ) : ℂ := ∑ i, α i * Jq q (w i)

theorem Jq_smul (ω : ℂ) (hω : ‖ω‖ = 1) (z : ℂ) : Jq q (ω * z) = ω ^ q * Jq q z := by
  unfold Jq
  rw [norm_mul, hω, one_mul, mul_div_assoc, mul_pow]; ring

theorem H_smul (α : ι → ℂ) (ω : ℂ) (hω : ‖ω‖ = 1) (w : ι → ℂ) :
    H q α (ω • w) = ω ^ q * H q α w := by
  unfold H
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Jq_smul q ω hω]; ring

/-- A decoder for `q ≥ 3` in the sense of 352 Section 2.1, as far as the theorem uses it.
`W` is the decoder's selection of a maximiser of `A(c)` for every labeling; it is a parameter, so
it cannot depend on `(α, e)`. For every labeling there are a unit phase `γc` with
`γc^q H(W c) > 0` whenever `H(W c) ≠ 0`, and a constant `t`, such that the label at `i` is `k + t`
whenever `e_i γc (W c)_i` lies strictly inside sector `k`. Labels at ties and zero coordinates are
free. -/
def IsPhaseDecoder (L : ℕ) (W : QLab ι q → ι → ℂ) (α e : ι → ℂ)
    (s : QLab ι q → ι → ZMod q) : Prop :=
  ∀ c, Anti q c → IsMaximiser (2 * L) (phaseAdj G q c) (W c) ∧ ∃ (γc : ℂ) (t : ZMod q),
    ‖γc‖ = 1 ∧
    (H q α (W c) ≠ 0 → ∃ b : ℝ, 0 < b ∧ γc ^ q * H q α (W c) = (b : ℂ)) ∧
    ∀ (i : ι) (k : ℕ), e i * (γc * W c i) ≠ 0 →
      |Complex.arg (e i * (γc * W c i) * (zeta q)⁻¹ ^ k)| < Real.pi / q →
      s c i = (k : ZMod q) + t

open Classical in
/-- `c` is `L`-good for `s` (Xiao (4.2)): for every antisymmetric `a` supported on at most `L`
edges, `s(c + a) - s(c)` agrees with a constant outside at most `n/20` vertices. -/
def LGoodQ (L : ℕ) (s : QLab ι q → ι → ZMod q) (c : QLab ι q) : Prop :=
  ∀ a : QLab ι q, Anti q a → (suppQ G q a).card ≤ L → ∃ t : ZMod q,
    ((univ.filter (fun i => s (addL q c a) i - s c i ≠ t)).card : ℝ)
      ≤ (Fintype.card ι : ℝ) / 20

/-- **Theorem B on a graph, deterministic part.** Hypotheses beyond the spectral ones: the events
of the by-hand proof, for one fixed `(α, e)`:
`hH` (`E_H`: `H(v) ≠ 0`, with `γ` its phase and `h0 = |H(v)|`), `hU` (`E_U`: for every
perturbation `a` on at most `L` edges, `H` at the aligned multiple `alignPhase • W (c + a)` of the
decoder's selected maximiser is within `|H(v)| sin(q β/2)` of `H(v)`), and `Bnd` with `hBnd` (`E_B`, inside `hcond`).
Then `c` is `L`-good. -/
theorem theoremB_graph (hq : 3 ≤ q) {L : ℕ} {W : QLab ι q → ι → ℂ} {α e : ι → ℂ}
    (he : ∀ i, e i ≠ 0)
    {s : QLab ι q → ι → ZMod q} (hs : IsPhaseDecoder G q L W α e s)
    {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (S : Spectral (phaseAdj G q c) v lam1 lam2 Delta mu L)
    {ρ eps0 β : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ)
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q)
    {γ : ℂ} (hγ : ‖γ‖ = 1) {h0 : ℝ} (hh0 : 0 < h0) (hH : γ ^ q * H q α v = (h0 : ℂ))
    (hU : ∀ a : QLab ι q, Anti q a → (suppQ G q a).card ≤ L →
      ‖H q α (alignPhase v (endsQ G q a) (W (addL q c a)) • W (addL q c a)) - H q α v‖
        < ‖H q α v‖ * Real.sin (q * β / 2))
    (Bnd : Finset ι)
    (hBnd : ∀ i, i ∉ Bnd → ∃ k : ℕ,
      |Complex.arg (e i * (γ * v i) * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (Bnd.card : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20) :
    LGoodQ G q L s c := by
  classical
  intro a ha hsupp
  have hI : (endsQ G q a).card ≤ 2 * L := le_trans (endsQ_card G q a) (by omega)
  have hca : Anti q (addL q c a) := fun i j => by simp [addL, hc i j, ha i j]; ring
  obtain ⟨hw0, γ0, t0, hγ0, hpos0, hlab0⟩ := hs c hc
  obtain ⟨hw', γ', t', hγ', hpos', hlab'⟩ := hs (addL q c a) hca
  set w0 := W c with hw0def
  set w' := W (addL q c a) with hw'def
  have hγne : γ ≠ 0 := fun h => by rw [h] at hγ; simp at hγ
  have hq1 : 1 ≤ q := by omega
  -- the zero perturbation
  have hzero : Anti q (fun (_ _ : ι) => (0 : ZMod q)) := fun i j => by simp
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_4
  have hends0 : endsQ G q (fun (_ _ : ι) => (0 : ZMod q)) = ∅ := by
    unfold endsQ; ext i; simp
  have hsupp0 : suppQ G q (fun (_ _ : ι) => (0 : ZMod q)) = ∅ := by
    unfold suppQ; ext x; simp
  have hadd0 : addL q c (fun (_ _ : ι) => (0 : ZMod q)) = c := by
    funext i j; simp [addL]
  -- Step 3 for one maximiser
  have step3 : ∀ (I : Finset ι) (w : ι → ℂ) (γc : ℂ), ‖γc‖ = 1 →
      (H q α w ≠ 0 → ∃ b : ℝ, 0 < b ∧ γc ^ q * H q α w = (b : ℂ)) →
      ‖H q α (alignPhase v I w • w) - H q α v‖ < ‖H q α v‖ * Real.sin (q * β / 2) →
        ∃ (j : ℕ) (p : ℂ), p ≠ 0 ∧ |Complex.arg p| ≤ β / 2 ∧
          ∀ i, γc * w i = zeta q ^ j * p * (γ * (alignPhase v I w * w i)) := by
    intro I w γc hγc hposc hclose
    set ω := alignPhase v I w with hωdef
    have hω : ‖ω‖ = 1 := alignPhase_norm v I w
    have hωne : ω ≠ 0 := fun h => by rw [h] at hω; simp at hω
    have hHv : H q α v ≠ 0 := by
      intro h; rw [h] at hH; simp at hH
      exact hh0.ne' (by exact_mod_cast hH.symm)
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqβ : (q : ℝ) * β / 2 ≤ Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left hβ hqpos.le
      rw [mul_div_cancel₀ _ hqpos.ne'] at this; linarith
    obtain ⟨hHw, _⟩ := arg_close (δ := q * β / 2) (by positivity) hqβ hHv hclose
    have hHw0 : H q α w ≠ 0 := by
      intro h; apply hHw; rw [H_smul q α ω hω, h, mul_zero]
    obtain ⟨b, hb, hbeq⟩ := hposc hHw0
    have hnorm : ‖γc / ω‖ = 1 := by rw [norm_div, hγc, hω]; simp
    have hwb : (γc / ω) ^ q * H q α (ω • w) = (b : ℂ) := by
      rw [H_smul q α ω hω, div_pow, ← hbeq]; field_simp
    obtain ⟨j, p, hp, harg, heq⟩ :=
      phase_step hq1 hβ0 hβ hγ hnorm hh0 hb hH hwb hclose
    refine ⟨j, p, hp, harg, fun i => ?_⟩
    have : γc = zeta q ^ j * p * γ * ω := by
      rw [← heq]; field_simp
    rw [this]; ring
  have hph' := step3 (endsQ G q a) w' γ' hγ' hpos' (hU a ha hsupp)
  have hph0 := step3 ∅ w0 γ0 hγ0 hpos0 (by
      have := hU (fun (_ _ : ι) => (0 : ZMod q)) hzero (by rw [hsupp0]; simp)
      rw [hadd0, hends0] at this
      exact this)
  obtain ⟨t, hcount⟩ := theoremB_core hq S hρ1 hρ2 hρ heps hβ0 hβ hI
    (fun i j h => phaseAdj_agree G q c ha i j h) hw0 hw' e he γ hγne
    (fun i => γ0 * w0 i) (fun i => γ' * w' i) hph' hph0 Bnd hBnd hcond
  refine ⟨t + t' - t0, le_trans ?_ hcount⟩
  have hsub : univ.filter (fun i => s (addL q c a) i - s c i ≠ t + t' - t0)
      ⊆ univ.filter (fun i => ¬ ∃ k k' : ℕ,
        (e i * (γ0 * w0 i) ≠ 0 ∧
          |Complex.arg (e i * (γ0 * w0 i) * (zeta q)⁻¹ ^ k)| < Real.pi / q) ∧
        (e i * (γ' * w' i) ≠ 0 ∧
          |Complex.arg (e i * (γ' * w' i) * (zeta q)⁻¹ ^ k')| < Real.pi / q) ∧
        ((k' : ℕ) : ZMod q) - ((k : ℕ) : ZMod q) = t) := by
    intro i hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hgood => ?_⟩
    obtain ⟨k, k', ⟨hne0, hin0⟩, ⟨hne', hin'⟩, hkt⟩ := hgood
    apply (Finset.mem_filter.1 hi).2
    rw [hlab' i k' hne' hin', hlab0 i k hne0 hin0, ← hkt]; ring
  exact_mod_cast Finset.card_le_card hsub

/-! ### (F1) for `phaseAdj`, `E0 < lam1` from condition (D), and Theorem B with (D) as the only
smallness hypothesis -/

theorem phaseAdj_low (c : QLab ι q) (Delta : ℝ)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta) (x : ι → ℂ) :
    -Delta * nsq x ≤ qf (phaseAdj G q c) x := by
  have hterm : ∀ i j, -((if G.Adj i j then (1 : ℝ) else 0) * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)
      ≤ (star x i * (phaseAdj G q c i j * x j)).re := by
    intro i j
    unfold phaseAdj
    by_cases h : G.Adj i j
    · simp only [h, ite_true]
      have h1 : |(star x i * (zp q (c i j) * x j)).re| ≤ ‖star x i * (zp q (c i j) * x j)‖ :=
        Complex.abs_re_le_norm _
      have h2 : ‖star x i * (zp q (c i j) * x j)‖ = ‖x i‖ * ‖x j‖ := by
        rw [norm_mul, norm_mul, norm_zp]; simp
      rw [h2] at h1
      have := (abs_le.1 h1).1
      nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
    · simp [h]
  have hqf : qf (phaseAdj G q c) x = ∑ i, ∑ j, (star x i * (phaseAdj G q c i j * x j)).re := by
    unfold qf dotProduct mulVec dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Complex.re_sum]
  have h1 : ∑ i, ∑ j, -((if G.Adj i j then (1 : ℝ) else 0) * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)
      ≤ qf (phaseAdj G q c) x := by
    rw [hqf]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
  have h2 : ∑ i, ∑ j, ((if G.Adj i j then (1 : ℝ) else 0) * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)
      = ∑ i, (∑ j, (if G.Adj i j then (1 : ℝ) else 0)) * ‖x i‖ ^ 2 := by
    have e1 : ∑ i, ∑ j, ((if G.Adj i j then (1 : ℝ) else 0) * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)
        = (∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * ‖x i‖ ^ 2) / 2
          + (∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * ‖x j‖ ^ 2) / 2 := by
      rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have e2 : ∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * ‖x j‖ ^ 2
        = ∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * ‖x i‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      by_cases h : G.Adj i j
      · simp [h, h.symm]
      · have h' : ¬ G.Adj j i := fun hh => h hh.symm
        simp [h, h']
    rw [e1, e2]
    have e3 : ∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * ‖x i‖ ^ 2
        = ∑ i, (∑ j, (if G.Adj i j then (1 : ℝ) else 0)) * ‖x i‖ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
    rw [e3]; ring
  have h3 : ∑ i, (∑ j, (if G.Adj i j then (1 : ℝ) else 0)) * ‖x i‖ ^ 2 ≤ Delta * nsq x := by
    unfold nsq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := hdeg i
    nlinarith [sq_nonneg ‖x i‖]
  have h4 : ∑ i, ∑ j, -((if G.Adj i j then (1 : ℝ) else 0) * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)
      = -∑ i, ∑ j, ((if G.Adj i j then (1 : ℝ) else 0) * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_neg_distrib])
  rw [h4, h2] at h1
  linarith

omit [DecidableEq ι] in
/-- Condition (D) implies `E0 < lam1`. -/
theorem small_of_condD [Nonempty ι] {v : ι → ℂ} {lam1 Delta mu ρ eps0 β B : ℝ} {L : ℕ}
    (hv1 : nsq v = 1) (hlam : 0 < lam1) (hD : 0 ≤ Delta) (hmu : 0 ≤ mu)
    (hρ1 : 1 ≤ ρ * lam1) (hρ : 0 ≤ ρ) (heps : 0 < eps0) (hB : 0 ≤ B)
    (hsin : 0 < Real.sin (β / 2))
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + B + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20) :
    (2 * lam1 + Delta) * mu < lam1 := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have he2 : 0 < eps0 ^ 2 := by positivity
  set r : ℝ := Real.sin (β / 2) with hr
  have hr1 : r ≤ 1 := Real.sin_le_one _
  have hden : 0 < eps0 ^ 2 * r ^ 2 := by positivity
  set E0 : ℝ := (2 * lam1 + Delta) * mu with hE0
  have hE0nn : 0 ≤ E0 := mul_nonneg (by linarith) hmu
  set Sm := univ.filter (fun i => ‖v i‖ ^ 2 * N < eps0 ^ 2) with hSm
  have hterm : 0 ≤ N * (ρ * E0) / (eps0 ^ 2 * r ^ 2) :=
    div_nonneg (mul_nonneg hNpos.le (mul_nonneg hρ hE0nn)) hden.le
  have hL : (0 : ℝ) ≤ 2 * (L : ℝ) := by positivity
  have hSmc : (Sm.card : ℝ) ≤ N / 20 := by linarith
  have hbig : eps0 ^ 2 * ((Smᶜ).card : ℝ) ≤ N := by
    have h1 : eps0 ^ 2 * ((Smᶜ).card : ℝ) = ∑ _i ∈ Smᶜ, eps0 ^ 2 := by simp [mul_comm]
    have h2 : ∑ _i ∈ Smᶜ, eps0 ^ 2 ≤ ∑ i ∈ Smᶜ, ‖v i‖ ^ 2 * N := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have : i ∉ Sm := Finset.mem_compl.1 hi
      by_contra hlt
      exact this (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hlt⟩)
    have h3 : ∑ i ∈ Smᶜ, ‖v i‖ ^ 2 * N ≤ ∑ i, ‖v i‖ ^ 2 * N :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (sq_nonneg _) hNpos.le)
    have h4 : ∑ i, ‖v i‖ ^ 2 * N = N := by
      rw [← Finset.sum_mul]
      have : ∑ i, ‖v i‖ ^ 2 = nsq v := rfl
      rw [this, hv1, one_mul]
    linarith
  have hcompl : ((Smᶜ).card : ℝ) = N - Sm.card := by
    have := Finset.card_compl Sm
    rw [this, hN, Nat.cast_sub (Finset.card_le_univ Sm)]
  have heps2 : eps0 ^ 2 ≤ 20 / 19 := by
    rw [hcompl] at hbig
    have h19 : eps0 ^ 2 * (19 / 20) ≤ 1 := by
      by_contra hgt
      have := not_le.1 hgt
      nlinarith
    linarith
  have hρE : ρ * E0 ≤ eps0 ^ 2 / 40 := by
    have hSm0 : (0 : ℝ) ≤ (Sm.card : ℝ) := Nat.cast_nonneg _
    have h2 : N * (ρ * E0) / (eps0 ^ 2 * r ^ 2) ≤ N / 40 := by linarith
    rw [div_le_iff₀ hden] at h2
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have h30 : N / 40 * (eps0 ^ 2 * r ^ 2) ≤ N / 40 * (eps0 ^ 2 * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 he2.le) (by positivity)
    have h3 : N * (ρ * E0) ≤ N * (eps0 ^ 2 / 40) := by linarith
    exact le_of_mul_le_mul_left h3 hNpos
  have h5 : E0 ≤ lam1 * (ρ * E0) := by nlinarith
  have h6 : lam1 * (ρ * E0) ≤ lam1 * (1 / 38) := by
    apply mul_le_mul_of_nonneg_left _ hlam.le
    linarith
  linarith

/-- **Theorem B on a graph with condition (D) as the only smallness hypothesis.** -/
theorem theoremB_cond [Nonempty ι] (hq : 3 ≤ q) {L : ℕ} {W : QLab ι q → ι → ℂ} {α e : ι → ℂ}
    (he : ∀ i, e i ≠ 0)
    {s : QLab ι q → ι → ZMod q} (hs : IsPhaseDecoder G q L W α e s)
    {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ eps0 β : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ)
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q)
    {γ : ℂ} (hγ : ‖γ‖ = 1) {h0 : ℝ} (hh0 : 0 < h0) (hH : γ ^ q * H q α v = (h0 : ℂ))
    (hU : ∀ a : QLab ι q, Anti q a → (suppQ G q a).card ≤ L →
      ‖H q α (alignPhase v (endsQ G q a) (W (addL q c a)) • W (addL q c a)) - H q α v‖
        < ‖H q α v‖ * Real.sin (q * β / 2))
    (Bnd : Finset ι)
    (hBnd : ∀ i, i ∉ Bnd → ∃ k : ℕ,
      |Complex.arg (e i * (γ * v i) * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (Bnd.card : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20) :
    LGoodQ G q L s c := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hD : 0 ≤ Delta :=
    le_trans (Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)) (hdeg i0)
  have hmu : 0 ≤ mu := le_trans (mass_nonneg ∅ v) (hflat ∅ (by simp))
  have hgap : lam2 < lam1 := by
    by_contra h
    have : lam1 - lam2 ≤ 0 := by linarith [not_lt.1 h]
    nlinarith
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hβpi : β / 2 < Real.pi := by
    have : Real.pi / q ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hq3
    linarith [Real.pi_pos]
  have hsin : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hβpi
  have : Nonempty ι := ⟨i0⟩
  exact theoremB_graph G q hq he hs hc
    { herm := phaseAdj_herm G q hc, unit := hv1, eig := hv, pos := hlam, gap := hgap, deg := hD,
      low := phaseAdj_low G q c Delta hdeg, top := htop, flat := hflat,
      small := small_of_condD hv1 hlam hD hmu hρ1 hρ heps (Nat.cast_nonneg _) hsin hcond }
    hρ1 hρ2 hρ heps hβ0 hβ hγ hh0 hH hU Bnd hBnd hcond

/-! ### Existence of maximisers, gauge covariance, uniqueness of sectors -/

theorem del_continuous (J : Finset ι) : Continuous (del J) := by
  classical
  refine continuous_pi (fun i => ?_)
  by_cases h : i ∈ J
  · simp only [del, h, ite_true]; exact continuous_const
  · simp only [del, h, ite_false]; exact continuous_apply i

private theorem wm__gh_jkivilin_536f7510_4 : True := trivial

theorem qf_continuous (A : Matrix ι ι ℂ) : Continuous (qf A) := by
  unfold qf dotProduct mulVec dotProduct
  simp only [Pi.star_apply, RCLike.star_def]
  fun_prop

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_5
private theorem wm__gh_jkivilin_536f7510_5 : True := trivial

theorem Phi_continuous (M : ℕ) (A : Matrix ι ι ℂ) : Continuous (Phi M A) := by
  unfold Phi
  exact Continuous.finset_inf'_apply (small_nonempty M)
    (fun J _ => (qf_continuous A).comp (del_continuous J))

theorem exists_maximiser [Nonempty ι] (M : ℕ) (A : Matrix ι ι ℂ) : ∃ w, IsMaximiser M A w := by
  classical
  let S : Set (ι → ℂ) := {w | nsq w = 1}
  have hclosed : IsClosed S := by
    have hc : Continuous (fun w : ι → ℂ => nsq w) := by unfold nsq; fun_prop
    exact isClosed_eq hc continuous_const
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℂ)) (r := 1)).subset ?_
    intro w hw
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hw1 : nsq w = 1 := hw
    have hle : ‖w i‖ ^ 2 ≤ nsq w := by
      unfold nsq
      exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have h0 : 0 ≤ ‖w i‖ := norm_nonneg _
    nlinarith
  have hcompact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hne : S.Nonempty := by
    refine ⟨Pi.single i0 1, ?_⟩
    show nsq (Pi.single i0 (1 : ℂ)) = 1
    unfold nsq
    rw [Finset.sum_eq_single i0]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i0) h
  obtain ⟨w, hwS, hmax⟩ := hcompact.exists_isMaxOn hne (Phi_continuous M A).continuousOn
  exact ⟨w, hwS, fun u hu => hmax hu⟩

/-- The coboundary `B^T g`: the ordered pair `(i, j)` gets `g i - g j`. -/
def gaugeQ (g : ι → ZMod q) : QLab ι q := fun i j => g i - g j

/-- `D_g w`. -/
def flipQ (g : ι → ZMod q) (w : ι → ℂ) : ι → ℂ := fun i => zp q (g i) * w i

theorem zp_conj_mul (a : ZMod q) : (starRingEnd ℂ) (zp q a) * zp q a = 1 := by
  rw [Complex.conj_mul', norm_zp]; simp

/-- (F2): `A(c + B^T g) = D_g A(c) D_g^*`. -/
theorem phaseAdj_gauge (c : QLab ι q) (g : ι → ZMod q) (i j : ι) :
    phaseAdj G q (addL q c (gaugeQ q g)) i j
      = zp q (g i) * phaseAdj G q c i j * (starRingEnd ℂ) (zp q (g j)) := by
  unfold phaseAdj
  by_cases hadj : G.Adj i j
  · simp only [hadj, ite_true, addL, gaugeQ]
    rw [sub_eq_add_neg, zp_add, zp_add, zp_neg]; ring
  · simp only [hadj, ite_false]; ring

theorem qf_gauge (c : QLab ι q) (g : ι → ZMod q) (x : ι → ℂ) :
    qf (phaseAdj G q (addL q c (gaugeQ q g))) (flipQ q g x) = qf (phaseAdj G q c) x := by
  unfold qf
  congr 1
  unfold dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show star (flipQ q g x) i * (phaseAdj G q (addL q c (gaugeQ q g)) i j * flipQ q g x j)
    = star x i * (phaseAdj G q c i j * x j)
  rw [phaseAdj_gauge]
  simp only [flipQ, Pi.star_apply, RCLike.star_def, map_mul]
  have h1 := zp_conj_mul q (g i)
  have h2 := zp_conj_mul q (g j)
  calc (starRingEnd ℂ) (zp q (g i)) * (starRingEnd ℂ) (x i) *
        (zp q (g i) * phaseAdj G q c i j * (starRingEnd ℂ) (zp q (g j)) * (zp q (g j) * x j))
      = ((starRingEnd ℂ) (zp q (g i)) * zp q (g i)) * ((starRingEnd ℂ) (zp q (g j)) * zp q (g j))
          * ((starRingEnd ℂ) (x i) * (phaseAdj G q c i j * x j)) := by ring
    _ = (starRingEnd ℂ) (x i) * (phaseAdj G q c i j * x j) := by rw [h1, h2]; ring

theorem del_flipQ (J : Finset ι) (g : ι → ZMod q) (w : ι → ℂ) :
    del J (flipQ q g w) = flipQ q g (del J w) := by
  funext i
  by_cases h : i ∈ J <;> simp [del, flipQ, h]

theorem nsq_flipQ (g : ι → ZMod q) (w : ι → ℂ) : nsq (flipQ q g w) = nsq w := by
  unfold nsq flipQ
  exact Finset.sum_congr rfl (fun i _ => by rw [norm_mul, norm_zp, one_mul])

theorem flipQ_neg_flipQ (g : ι → ZMod q) (w : ι → ℂ) :
    flipQ q g (flipQ q (fun i => -g i) w) = w := by
  funext i
  unfold flipQ
  rw [← mul_assoc, mul_comm (zp q (g i)), zp_neg_mul, one_mul]

theorem Phi_gauge (M : ℕ) (c : QLab ι q) (g : ι → ZMod q) (w : ι → ℂ) :
    Phi M (phaseAdj G q (addL q c (gaugeQ q g))) (flipQ q g w) = Phi M (phaseAdj G q c) w := by
  unfold Phi
  congr 1
  funext J
  rw [del_flipQ, qf_gauge]

theorem isMaximiser_gauge {M : ℕ} {c : QLab ι q} (g : ι → ZMod q) {w : ι → ℂ}
    (hw : IsMaximiser M (phaseAdj G q c) w) :
    IsMaximiser M (phaseAdj G q (addL q c (gaugeQ q g))) (flipQ q g w) := by
  refine ⟨by rw [nsq_flipQ]; exact hw.1, fun u hu => ?_⟩
  rw [Phi_gauge]
  have h1 : Phi M (phaseAdj G q (addL q c (gaugeQ q g))) u
      = Phi M (phaseAdj G q c) (flipQ q (fun i => -g i) u) := by
    conv_lhs => rw [← flipQ_neg_flipQ q g u]
    rw [Phi_gauge]
  rw [h1]
  exact hw.2 _ (by rw [nsq_flipQ]; exact hu)

theorem zp_pow_q (a : ZMod q) : zp q a ^ q = 1 := by
  unfold zp
  rw [← pow_mul, mul_comm, pow_mul, zeta_pow_q, one_pow]

/-- `H(D_g w) = H(w)`. -/
theorem H_gauge (α : ι → ℂ) (g : ι → ZMod q) (w : ι → ℂ) : H q α (flipQ q g w) = H q α w := by
  unfold H flipQ
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Jq_smul q _ (norm_zp q (g i)), zp_pow_q, one_mul]

/-- A `q`-th root of unity with argument below `2π/q` in absolute value is `1`. -/
theorem root_arg_small {u : ℂ} (hu : u ^ q = 1) (harg : |Complex.arg u| < 2 * Real.pi / q) :
    u = 1 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hprim : IsPrimitiveRoot (zeta q) q := by
    unfold zeta; exact Complex.isPrimitiveRoot_exp q hq0
  obtain ⟨m, hm, hmu⟩ := hprim.eq_pow_of_pow_eq_one hu
  by_cases hm0 : m = 0
  · rw [← hmu, hm0, pow_zero]
  exfalso
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have hmq : (m : ℝ) + 1 ≤ q := by exact_mod_cast hm
  set θ : ℝ := 2 * Real.pi * m / q with hθ
  have hpow : zeta q ^ m = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold zeta
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hθ]; push_cast; field_simp
  have hθlo : 2 * Real.pi / q ≤ θ := by
    rw [hθ]; apply div_le_div_of_nonneg_right _ hqpos.le
    nlinarith [Real.pi_pos]
  have hθhi : θ ≤ 2 * Real.pi - 2 * Real.pi / q := by
    have h1 : 2 * Real.pi * m / q ≤ 2 * Real.pi * (q - 1) / q :=
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hqpos.le
    have h2 : 2 * Real.pi * ((q : ℝ) - 1) / q = 2 * Real.pi - 2 * Real.pi / q := by
      field_simp
    rw [hθ]; linarith
  have hqpi : 0 < 2 * Real.pi / q := by positivity
  have hargI : ∀ φ : ℝ, -Real.pi < φ → φ ≤ Real.pi →
      Complex.arg (Complex.exp ((φ : ℂ) * Complex.I)) = φ := by
    intro φ h1 h2
    rw [Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2 ⟨h1, by linarith⟩]
  rw [← hmu, hpow] at harg
  by_cases hcase : θ ≤ Real.pi
  · rw [hargI θ (by linarith [Real.pi_pos]) hcase, abs_of_pos (by linarith)] at harg
    linarith
  · have hθ' : Complex.exp ((θ : ℂ) * Complex.I)
        = Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      have : ((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I
          = (θ : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hθ', hargI (θ - 2 * Real.pi) (by linarith [not_le.1 hcase]) (by linarith [Real.pi_pos]),
      abs_of_neg (by linarith)] at harg
    linarith

open Classical in
/-- Sectors are unique modulo `q`. -/
theorem sector_unique (hq2 : 2 ≤ q) {z : ℂ} (hz : z ≠ 0) {k0 k1 : ℕ}
    (h0 : |Complex.arg (z * (zeta q)⁻¹ ^ k0)| < Real.pi / q)
    (h1 : |Complex.arg (z * (zeta q)⁻¹ ^ k1)| < Real.pi / q) :
    ((k0 : ℕ) : ZMod q) = ((k1 : ℕ) : ZMod q) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hζ := zeta_ne_zero q
  have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hpiq : Real.pi / q ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hq2r
  set u0 := z * (zeta q)⁻¹ ^ k0 with hu0
  set u1 := z * (zeta q)⁻¹ ^ k1 with hu1
  have hu0ne : u0 ≠ 0 := mul_ne_zero hz (pow_ne_zero _ (inv_ne_zero hζ))
  have hu1ne : u1 ≠ 0 := mul_ne_zero hz (pow_ne_zero _ (inv_ne_zero hζ))
  have a0 := abs_lt.1 h0
  have a1 := abs_lt.1 h1
  have harg1 : Complex.arg u1⁻¹ = -Complex.arg u1 := by
    rw [Complex.arg_inv]
    have : Complex.arg u1 ≠ Real.pi := by intro h; rw [h] at a1; linarith [a1.2]
    simp only [this, ↓reduceIte]
  have hratio : Complex.arg (u0 * u1⁻¹) = Complex.arg u0 - Complex.arg u1 := by
    rw [Complex.arg_mul hu0ne (inv_ne_zero hu1ne), harg1]
    · ring
    · rw [harg1]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, Real.pi_pos]
  have hρ : u0 * u1⁻¹ = zeta q ^ k1 * (zeta q)⁻¹ ^ k0 := by
    rw [hu0, hu1, mul_inv, inv_pow, inv_pow, inv_inv]
    field_simp
  have hpowq : (zeta q ^ k1 * (zeta q)⁻¹ ^ k0) ^ q = 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k1, mul_comm k0, pow_mul, pow_mul, zeta_pow_q,
      inv_pow, zeta_pow_q]; simp
  have hsmall : |Complex.arg (zeta q ^ k1 * (zeta q)⁻¹ ^ k0)| < 2 * Real.pi / q := by
    rw [← hρ, hratio, abs_lt]
    have : 2 * Real.pi / q = Real.pi / q + Real.pi / q := by ring
    constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]
  have hone := root_arg_small q hpowq hsmall
  have heq : zeta q ^ k1 = zeta q ^ k0 := by
    have h := hone
    rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hζ)] at h
    exact h
  have hprim : IsPrimitiveRoot (zeta q) q := by
    unfold zeta; exact Complex.isPrimitiveRoot_exp q hq0
  have hmod : k1 ≡ k0 [MOD q] := by
    have h' : zeta q ^ (k1 % q) = zeta q ^ (k0 % q) := by
      rw [zeta_pow_mod, zeta_pow_mod, heq]
    exact hprim.pow_inj (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0))
      (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)) h'
  exact ((ZMod.natCast_eq_natCast_iff k1 k0 q).2 hmod).symm

/-! ### A phase decoder exists: (B1)-(B4) by choice on gauge classes -/

/-- A unit `γ` with `γ^q z > 0`. -/
theorem exists_phase {z : ℂ} (hz : z ≠ 0) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∃ b : ℝ, 0 < b ∧ γ ^ q * z = (b : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  refine ⟨Complex.exp (((-Complex.arg z / q : ℝ) : ℂ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, ‖z‖, norm_pos_iff.2 hz, ?_⟩
  have hz' := Complex.norm_mul_exp_arg_mul_I z
  set θ : ℝ := Complex.arg z with hθ
  set n : ℝ := ‖z‖ with hn
  rw [← Complex.exp_nat_mul, ← hz', mul_comm, mul_assoc, ← Complex.exp_add]
  have : (θ : ℂ) * Complex.I + (q : ℂ) * (((-θ / q : ℝ) : ℂ) * Complex.I) = 0 := by
    push_cast; field_simp; ring
  rw [this, Complex.exp_zero, mul_one]

/-- The phase of (B2): a unit `γ` with `γ^q H(w) > 0`, or `1` when `H(w) = 0`. -/
def gammaSel (α : ι → ℂ) (w : ι → ℂ) : ℂ :=
  if h : H q α w = 0 then 1 else Classical.choose (exists_phase q h)

theorem gammaSel_norm (α : ι → ℂ) (w : ι → ℂ) : ‖gammaSel q α w‖ = 1 := by
  unfold gammaSel
  split_ifs with h
  · simp
  · exact (Classical.choose_spec (exists_phase q h)).1

theorem gammaSel_pos (α : ι → ℂ) (w : ι → ℂ) (h : H q α w ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ gammaSel q α w ^ q * H q α w = (b : ℂ) := by
  unfold gammaSel
  split_ifs with h'
  · exact absurd h' h
  · exact (Classical.choose_spec (exists_phase q h')).2

open Classical in
/-- The rounding rule of (B3): the sector index if `z` is strictly inside a sector, else `0`. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_6
def roundQ (z : ℂ) : ZMod q :=
  if h : ∃ k : ℕ, z ≠ 0 ∧ |Complex.arg (z * (zeta q)⁻¹ ^ k)| < Real.pi / q
  then ((Classical.choose h : ℕ) : ZMod q) else 0

private theorem wm__gh_jkivilin_536f7510_6 : True := trivial

theorem roundQ_eq (hq2 : 2 ≤ q) {z : ℂ} {k : ℕ} (hz : z ≠ 0)
    (hin : |Complex.arg (z * (zeta q)⁻¹ ^ k)| < Real.pi / q) : roundQ q z = (k : ZMod q) := by
  unfold roundQ
  have h : ∃ k : ℕ, z ≠ 0 ∧ |Complex.arg (z * (zeta q)⁻¹ ^ k)| < Real.pi / q := ⟨k, hz, hin⟩
  rw [dif_pos h]
  exact sector_unique q hq2 hz (Classical.choose_spec h).2 hin

theorem zinv_pow_sub (a : ZMod q) : (zeta q)⁻¹ ^ (q - a.val) = zp q a := by
  have hle : a.val ≤ q := (ZMod.val_lt a).le
  have h1 : (zeta q)⁻¹ ^ (q - a.val) * (zeta q)⁻¹ ^ a.val = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hle, inv_pow, zeta_pow_q, inv_one]
  unfold zp
  have h2 : (zeta q)⁻¹ ^ a.val * zeta q ^ a.val = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (zeta_ne_zero q))]
  calc (zeta q)⁻¹ ^ (q - a.val)
      = (zeta q)⁻¹ ^ (q - a.val) * ((zeta q)⁻¹ ^ a.val * zeta q ^ a.val) := by rw [h2, mul_one]
    _ = ((zeta q)⁻¹ ^ (q - a.val) * (zeta q)⁻¹ ^ a.val) * zeta q ^ a.val := by ring
    _ = zeta q ^ a.val := by rw [h1, one_mul]

theorem phaseAdj_congr {c c' : QLab ι q} (h : ∀ i j, G.Adj i j → c i j = c' i j) :
    phaseAdj G q c = phaseAdj G q c' := by
  funext i j
  unfold phaseAdj
  by_cases hadj : G.Adj i j
  · simp only [hadj, ite_true]; rw [h i j hadj]
  · simp only [hadj, ite_false]

/-- Gauge equivalence of labelings, on the edges of `G`. -/
def gaugeSetoidQ : Setoid (QLab ι q) where
  r c c' := ∃ g : ι → ZMod q, ∀ i j, G.Adj i j → c' i j = c i j + (g i - g j)
  iseqv := {
    refl := fun c => ⟨fun _ => 0, fun i j _ => by simp⟩
    symm := by
      rintro c c' ⟨g, hg⟩
      refine ⟨fun i => -g i, fun i j hadj => ?_⟩
      rw [hg i j hadj]; ring
    trans := by
      rintro c c' c'' ⟨g, hg⟩ ⟨g', hg'⟩
      refine ⟨fun i => g i + g' i, fun i j hadj => ?_⟩
      rw [hg' i j hadj, hg i j hadj]; ring }

def repQ (x : Quotient (gaugeSetoidQ G q)) : QLab ι q := x.out

/-- (B1): the chosen maximiser on the representative of a class. -/
def wselQ [Nonempty ι] (L : ℕ) (x : Quotient (gaugeSetoidQ G q)) : ι → ℂ :=
  Classical.choose (exists_maximiser (2 * L) (phaseAdj G q (repQ G q x)))

theorem wselQ_spec [Nonempty ι] (L : ℕ) (x : Quotient (gaugeSetoidQ G q)) :
    IsMaximiser (2 * L) (phaseAdj G q (repQ G q x)) (wselQ G q L x) :=
  Classical.choose_spec (exists_maximiser (2 * L) (phaseAdj G q (repQ G q x)))

theorem rep_relQ (c : QLab ι q) : ∃ g : ι → ZMod q, ∀ i j, G.Adj i j →
    c i j = repQ G q (Quotient.mk (gaugeSetoidQ G q) c) i j + (g i - g j) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (gaugeSetoidQ G q) c))

def gaugeOfQ (c : QLab ι q) : ι → ZMod q := Classical.choose (rep_relQ G q c)

theorem gaugeOfQ_spec (c : QLab ι q) : ∀ i j, G.Adj i j →
    c i j = repQ G q (Quotient.mk (gaugeSetoidQ G q) c) i j
      + (gaugeOfQ G q c i - gaugeOfQ G q c j) :=
  Classical.choose_spec (rep_relQ G q c)

/-- The decoder's selection of a maximiser for every labeling: `D_g` applied to the chosen
maximiser of the representative. It does not involve `(α, e)`. -/
def Wsel [Nonempty ι] (L : ℕ) (c : QLab ι q) : ι → ℂ :=
  flipQ q (gaugeOfQ G q c) (wselQ G q L (Quotient.mk (gaugeSetoidQ G q) c))

theorem Wsel_max [Nonempty ι] (L : ℕ) (c : QLab ι q) :
    IsMaximiser (2 * L) (phaseAdj G q c) (Wsel G q L c) := by
  have hcong : phaseAdj G q c = phaseAdj G q
      (addL q (repQ G q (Quotient.mk (gaugeSetoidQ G q) c)) (gaugeQ q (gaugeOfQ G q c))) :=
    phaseAdj_congr G q (fun i j hadj => gaugeOfQ_spec G q c i j hadj)
  rw [hcong]
  exact isMaximiser_gauge G q _ (wselQ_spec G q L _)

/-- The decoder of 352 Section 2.1: (B2) phase, (B3) rounding at the representative, (B4) shift
by the gauge. -/
def phaseDecoder [Nonempty ι] (L : ℕ) (α e : ι → ℂ) (c : QLab ι q) : ι → ZMod q :=
  fun i =>
    roundQ q (e i * (gammaSel q α (wselQ G q L (Quotient.mk (gaugeSetoidQ G q) c))
      * wselQ G q L (Quotient.mk (gaugeSetoidQ G q) c) i)) + gaugeOfQ G q c i

/-- The decoder of (B1)-(B4) is a phase decoder with selection `Wsel`. -/
theorem phaseDecoder_isPhaseDecoder [Nonempty ι] (hq2 : 2 ≤ q) (L : ℕ) (α e : ι → ℂ) :
    IsPhaseDecoder G q L (Wsel G q L) α e (phaseDecoder G q L α e) := by
  intro c _
  set x := Quotient.mk (gaugeSetoidQ G q) c with hx
  set w := wselQ G q L x with hw
  set g := gaugeOfQ G q c with hg
  have hHW : H q α (Wsel G q L c) = H q α w := by
    unfold Wsel; rw [← hx, ← hw, H_gauge]
  refine ⟨Wsel_max G q L c, gammaSel q α w, 0, gammaSel_norm q α w, ?_, ?_⟩
  · intro hne
    rw [hHW] at hne ⊢
    exact gammaSel_pos q α w hne
  · intro i k hne hin
    have hWi : Wsel G q L c i = zp q (g i) * w i := rfl
    rw [hWi] at hne hin
    set z := e i * (gammaSel q α w * w i) with hz
    have hzne : z ≠ 0 := by
      intro h0
      apply hne
      have : e i * (gammaSel q α w * (zp q (g i) * w i)) = zp q (g i) * z := by rw [hz]; ring
      rw [this, h0, mul_zero]
    have hfac : z * (zeta q)⁻¹ ^ (k + (q - (g i).val))
        = e i * (gammaSel q α w * (zp q (g i) * w i)) * (zeta q)⁻¹ ^ k := by
      rw [pow_add, zinv_pow_sub, hz]; ring
    have hin' : |Complex.arg (z * (zeta q)⁻¹ ^ (k + (q - (g i).val)))| < Real.pi / q := by
      rw [hfac]; exact hin
    have hround := roundQ_eq q hq2 hzne hin'
    show roundQ q z + g i = (k : ZMod q) + 0
    rw [hround, Nat.cast_add, Nat.cast_sub (ZMod.val_lt (g i)).le, ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    ring

/-- (F3) for functions with values in any type. -/
theorem const_of_edges {β : Type} (hG : G.Connected) (d : ι → β)
    (hd : ∀ i j, G.Adj i j → d i = d j) : ∀ i j, d i = d j := by
  intro i j
  obtain ⟨p⟩ := hG.preconnected i j
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hd _ _ h).trans ih

/-- **Equivariance (Xiao (4.1))** on a connected graph: `s(c + B^T h) = s(c) + h` up to a
constant, on every input. -/
theorem phaseDecoder_equivariant [Nonempty ι] (hG : G.Connected) (L : ℕ) (α e : ι → ℂ)
    (c : QLab ι q) (h : ι → ZMod q) :
    ∃ t : ZMod q, ∀ i, phaseDecoder G q L α e (addL q c (gaugeQ q h)) i
      = phaseDecoder G q L α e c i + h i + t := by
  have hq : Quotient.mk (gaugeSetoidQ G q) (addL q c (gaugeQ q h))
      = Quotient.mk (gaugeSetoidQ G q) c :=
    Quotient.sound (show (gaugeSetoidQ G q).r _ _ from
      (gaugeSetoidQ G q).iseqv.symm ⟨h, fun i j _ => rfl⟩)
  have h1 := gaugeOfQ_spec G q (addL q c (gaugeQ q h))
  rw [hq] at h1
  have h0 := gaugeOfQ_spec G q c
  set c0 := repQ G q (Quotient.mk (gaugeSetoidQ G q) c) with hc0
  set g' := gaugeOfQ G q (addL q c (gaugeQ q h)) with hg'
  set g := gaugeOfQ G q c with hg
  have hd : ∀ i j, G.Adj i j → g' i - g i - h i = g' j - g j - h j := by
    intro i j hadj
    have e1 := h1 i j hadj
    have e0 := h0 i j hadj
    simp only [addL, gaugeQ] at e1
    rw [e0] at e1
    linear_combination -e1
  obtain ⟨i0⟩ := ‹Nonempty ι›
  refine ⟨g' i0 - g i0 - h i0, fun i => ?_⟩
  have hconst := const_of_edges G hG (fun i => g' i - g i - h i) hd i i0
  unfold phaseDecoder
  rw [hq, ← hg', ← hg, ← hconst]
  ring

/-- **Theorem B for the decoder of (B1)-(B4).** -/
theorem theoremB_phaseDecoder [Nonempty ι] (hq : 3 ≤ q) {L : ℕ} {α e : ι → ℂ}
    (he : ∀ i, e i ≠ 0) {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ eps0 β : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ)
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q)
    {γ : ℂ} (hγ : ‖γ‖ = 1) {h0 : ℝ} (hh0 : 0 < h0) (hH : γ ^ q * H q α v = (h0 : ℂ))
    (hU : ∀ a : QLab ι q, Anti q a → (suppQ G q a).card ≤ L →
      ‖H q α (alignPhase v (endsQ G q a) (Wsel G q L (addL q c a)) • Wsel G q L (addL q c a)) - H q α v‖
        < ‖H q α v‖ * Real.sin (q * β / 2))
    (Bnd : Finset ι)
    (hBnd : ∀ i, i ∉ Bnd → ∃ k : ℕ,
      |Complex.arg (e i * (γ * v i) * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (Bnd.card : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20) :
    LGoodQ G q L (phaseDecoder G q L α e) c :=
  theoremB_cond G q hq he (phaseDecoder_isPhaseDecoder G q (by omega) L α e) hc hv1 hv hlam hdeg
    htop hflat hρ1 hρ2 hρ heps hβ0 hβ hγ hh0 hH hU Bnd hBnd hcond

/-! ### U2: `J_q` is `(1 + 2q)`-Lipschitz -/

omit [NeZero q] in
theorem unit_pow_sub_pow {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) :
    ‖u ^ q - u' ^ q‖ ≤ q * ‖u - u'‖ := by
  have h := (Commute.all u u').mul_geom_sum₂ q
  rw [← h, norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans (norm_sum_le _ _) ?_
  have : ∀ i ∈ Finset.range q, ‖u ^ i * u' ^ (q - 1 - i)‖ ≤ 1 := by
    intro i _
    rw [norm_mul, norm_pow, norm_pow, hu, hu', one_pow, one_pow, one_mul]
  calc ∑ i ∈ Finset.range q, ‖u ^ i * u' ^ (q - 1 - i)‖
      ≤ ∑ _i ∈ Finset.range q, (1 : ℝ) := Finset.sum_le_sum this
    _ = q := by simp

theorem Jq_zero : Jq q 0 = 0 := by simp [Jq]

omit [NeZero q] in
theorem norm_Jq (z : ℂ) : ‖Jq q z‖ = ‖z‖ := by
  unfold Jq
  by_cases hz : z = 0
  · rw [hz]; simp
  · have hn : ‖z‖ ≠ 0 := by simpa using hz
    have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]; exact div_self hn
    rw [norm_mul, norm_pow, hu, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_norm]

/-- **U2.** `|J_q(z) - J_q(z')| ≤ (1 + 2q) |z - z'|`. -/
theorem Jq_lipschitz (z z' : ℂ) : ‖Jq q z - Jq q z'‖ ≤ (1 + 2 * q) * ‖z - z'‖ := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  by_cases hz' : z' = 0
  · rw [hz', Jq_zero, sub_zero, sub_zero, norm_Jq]
    nlinarith [norm_nonneg z]
  by_cases hz : z = 0
  · rw [hz, Jq_zero, zero_sub, zero_sub, norm_neg, norm_neg, norm_Jq]
    nlinarith [norm_nonneg z']
  have hn : ‖z‖ ≠ 0 := by simpa using hz
  have hn' : ‖z'‖ ≠ 0 := by simpa using hz'
  set u : ℂ := z / (‖z‖ : ℂ) with hu
  set u' : ℂ := z' / (‖z'‖ : ℂ) with hu'
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]; exact div_self hn
  have hun' : ‖u'‖ = 1 := by
    rw [hu', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]; exact div_self hn'
  have hnc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  have hnc' : (‖z'‖ : ℂ) ≠ 0 := by exact_mod_cast hn'
  have hzu : (‖z‖ : ℂ) * u = z := by
    rw [hu, mul_div_cancel₀ _ hnc]
  have hzu' : (‖z'‖ : ℂ) * u' = z' := by
    rw [hu', mul_div_cancel₀ _ hnc']
  have hdec : Jq q z - Jq q z'
      = ((‖z‖ : ℂ) - (‖z'‖ : ℂ)) * u ^ q + (‖z'‖ : ℂ) * (u ^ q - u' ^ q) := by
    unfold Jq; rw [← hu, ← hu']; ring
  have h1 : ‖((‖z‖ : ℂ) - (‖z'‖ : ℂ)) * u ^ q‖ ≤ ‖z - z'‖ := by
    rw [norm_mul, norm_pow, hun, one_pow, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_norm_sub_norm_le z z'
  have h2 : ‖(‖z'‖ : ℂ) * (u - u')‖ ≤ 2 * ‖z - z'‖ := by
    have : (‖z'‖ : ℂ) * (u - u') = ((‖z'‖ : ℂ) - (‖z‖ : ℂ)) * u + (z - z') := by
      rw [mul_sub, hzu', sub_mul, hzu]; ring
    rw [this]
    refine le_trans (norm_add_le _ _) ?_
    have : ‖((‖z'‖ : ℂ) - (‖z‖ : ℂ)) * u‖ ≤ ‖z - z'‖ := by
      rw [norm_mul, hun, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_7
      exact abs_norm_sub_norm_le z z'
    linarith
  have h3 : ‖(‖z'‖ : ℂ) * (u ^ q - u' ^ q)‖ ≤ q * (2 * ‖z - z'‖) := by
    have hp := unit_pow_sub_pow q hun hun'
    have hz0 : 0 ≤ ‖z'‖ := norm_nonneg _
    calc ‖(‖z'‖ : ℂ) * (u ^ q - u' ^ q)‖ = ‖z'‖ * ‖u ^ q - u' ^ q‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      _ ≤ ‖z'‖ * (q * ‖u - u'‖) := mul_le_mul_of_nonneg_left hp hz0
      _ = q * ‖(‖z'‖ : ℂ) * (u - u')‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]; ring
      _ ≤ q * (2 * ‖z - z'‖) := mul_le_mul_of_nonneg_left h2 hq0
  rw [hdec]
  refine le_trans (norm_add_le _ _) ?_
  linarith

end GraphQ

end SP360C

/-! ## Probability lemmas (the same statements as in ProbB.lean) -/

open MeasureTheory ProbabilityTheory

namespace SP360P

variable {ι : Type} [Fintype ι]

/-- **Hoeffding count.** -/
theorem count_tail {X : ι → Type} [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)] (B : ∀ i, Set (X i)) (hB : ∀ i, MeasurableSet (B i))
    (p t : ℝ) (hp : ∀ i, (ν i).real (B i) ≤ p) (ht : 0 ≤ t) :
    (Measure.pi ν).real {x | (p + t) * (Fintype.card ι : ℝ)
        ≤ ∑ i, (B i).indicator (fun _ => (1 : ℝ)) (x i)}
      ≤ Real.exp (-2 * (Fintype.card ι : ℝ) * t ^ 2) := by
  classical
  set μ := Measure.pi ν with hμ
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  let Y : ∀ i, X i → ℝ := fun i => (B i).indicator (fun _ => (1 : ℝ))
  have hYm : ∀ i, Measurable (Y i) := fun i => measurable_const.indicator (hB i)
  let m : ι → ℝ := fun i => ∫ ω, Y i (ω i) ∂μ
  have hm : ∀ i, m i = (ν i).real (B i) := by
    intro i
    have h1 : ∫ ω, Y i (ω i) ∂μ = ∫ y, Y i y ∂(ν i) := by
      have hmp := (measurePreserving_eval ν i).map_eq
      have := integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
        (f := Y i) (hYm i).aestronglyMeasurable
      rw [hmp] at this
      exact this.symm
    show ∫ ω, Y i (ω i) ∂μ = _
    rw [h1]
    show ∫ y, (B i).indicator (fun _ => (1 : ℝ)) y ∂(ν i) = _
    rw [integral_indicator_const _ (hB i)]
    simp
  -- sub-Gaussian centered coordinates
  have hsub : ∀ i ∈ (univ : Finset ι),
      HasSubgaussianMGF (fun ω : (∀ i, X i) => Y i (ω i) - m i)
        ((fun _ : ι => ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal)) i) μ := by
    intro i _
    have hae : AEMeasurable (fun ω : (∀ i, X i) => Y i (ω i)) μ :=
      ((hYm i).comp (measurable_pi_apply i)).aemeasurable
    have hb : ∀ᵐ ω ∂μ, (fun ω : (∀ i, X i) => Y i (ω i)) ω ∈ Set.Icc (0 : ℝ) 1 := by
      refine ae_of_all _ (fun ω => ?_)
      show (B i).indicator (fun _ => (1 : ℝ)) (ω i) ∈ Set.Icc (0 : ℝ) 1
      by_cases h : ω i ∈ B i <;> simp [h]
    exact hasSubgaussianMGF_of_mem_Icc hae hb
  have hindep : iIndepFun (fun i (ω : ∀ i, X i) => Y i (ω i) - m i) μ :=
    iIndepFun_pi (X := fun i y => Y i y - m i)
      (fun i => ((hYm i).sub measurable_const).aemeasurable)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hε : 0 ≤ t * n := mul_nonneg ht hn0
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub hε
  -- the event is contained in the centered one
  have hsubset : {x : (∀ i, X i) | (p + t) * n ≤ ∑ i, (B i).indicator (fun _ => (1 : ℝ)) (x i)}
      ⊆ {ω | t * n ≤ ∑ i ∈ (univ : Finset ι), (Y i (ω i) - m i)} := by
    intro x hx
    have hx' : (p + t) * n ≤ ∑ i, Y i (x i) := hx
    have hsum : ∑ i, m i ≤ p * n := by
      calc ∑ i, m i ≤ ∑ _i : ι, p := Finset.sum_le_sum (fun i _ => by rw [hm i]; exact hp i)
        _ = p * n := by simp [hn, mul_comm]
    show t * n ≤ ∑ i, (Y i (x i) - m i)
    rw [Finset.sum_sub_distrib]
    linarith
  have hmono : μ.real {x : (∀ i, X i) | (p + t) * n
      ≤ ∑ i, (B i).indicator (fun _ => (1 : ℝ)) (x i)}
      ≤ μ.real {ω | t * n ≤ ∑ i ∈ (univ : Finset ι), (Y i (ω i) - m i)} :=
    measureReal_mono hsubset (measure_ne_top _ _)
  refine le_trans hmono (le_trans hH ?_)
  -- the exponent
  have hc : ((∑ _i ∈ (univ : Finset ι), ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : NNReal) : ℝ)
      = n / 4 := by
    simp [hn]; ring
  rw [hc]
  by_cases hn1 : n = 0
  · rw [hn1]; simp
  · have hnpos : 0 < n := lt_of_le_of_ne hn0 (Ne.symm hn1)
    apply Real.exp_le_exp.2
    have : -(t * n) ^ 2 / (2 * (n / 4)) = -2 * n * t ^ 2 := by field_simp; ring
    rw [this]

/-! ### Gaussian tails for linear functionals (event E_U) -/

open scoped NNReal

/-- A centred real Gaussian has a sub-Gaussian moment generating function. -/
theorem subG_gaussian (v : ℝ≥0) : HasSubgaussianMGF (id : ℝ → ℝ) v (gaussianReal 0 v) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by
    rw [mgf_id_gaussianReal]
    simp

/-- **Gaussian tail.** For independent centred Gaussians `g_k` of variance `v` and real
coefficients `c_k`: `P(∑ c_k g_k ≥ ε) ≤ exp(-ε^2 / (2 v ∑ c_k^2))`. -/
theorem gaussian_linear_tail {κ : Type} [Fintype κ] (v : ℝ≥0) (c : κ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : κ => gaussianReal 0 v)).real {ω | ε ≤ ∑ k, c k * ω k}
      ≤ Real.exp (-ε ^ 2 / (2 * (v * ∑ k, c k ^ 2))) := by
  classical
  set μ := Measure.pi (fun _ : κ => gaussianReal 0 v) with hμ
  let cc : κ → ℝ≥0 := fun k => ‖c k‖₊ ^ 2 * v
  have hsub : ∀ k ∈ (univ : Finset κ),
      HasSubgaussianMGF (fun ω : κ → ℝ => c k * ω k) (cc k) μ := by
    intro k _
    have hmap : μ.map (fun ω : κ → ℝ => ω k) = gaussianReal 0 v :=
      (measurePreserving_eval (fun _ : κ => gaussianReal 0 v) k).map_eq
    have h1 : HasSubgaussianMGF (id ∘ fun ω : κ → ℝ => ω k) v μ :=
      HasSubgaussianMGF.of_map (measurable_pi_apply k).aemeasurable
        (by rw [hmap]; exact subG_gaussian v)
    convert h1.const_mul (c k) using 1
    · rfl
    · apply NNReal.eq
      simp [cc]
      rfl
  have hindep : iIndepFun (fun k (ω : κ → ℝ) => c k * ω k) μ :=
    iIndepFun_pi (X := fun k y => c k * y)
      (fun k => (measurable_const.mul measurable_id).aemeasurable)
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub hε
  have hsum : ((∑ k ∈ (univ : Finset κ), cc k : ℝ≥0) : ℝ) = v * ∑ k, c k ^ 2 := by
    rw [NNReal.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [cc]; ring
  rw [hsum] at hH
  exact hH

/-! ### U1: the tail of a complex Gaussian linear functional -/

/-- The complex vector with real parts `ω (inl i)` and imaginary parts `ω (inr i)`. -/
def alphaOf (ω : ι ⊕ ι → ℝ) : ι → ℂ := fun i => ⟨ω (Sum.inl i), ω (Sum.inr i)⟩

/-- The law of `α`: independent real and imaginary parts, each `N(0, 1/2)`. -/
def gaussMeasure (ι : Type) [Fintype ι] : Measure (ι ⊕ ι → ℝ) :=
  Measure.pi (fun _ : ι ⊕ ι => gaussianReal 0 (1 / 2))

private theorem wm__gh_jkivilin_536f7510_7 : True := trivial

instance : IsProbabilityMeasure (gaussMeasure ι) := by
  unfold gaussMeasure; infer_instance

/-- **U1.** For `α` with independent `N(0, 1/2)` real and imaginary parts and any fixed `y`:
`P(|∑ α_i y_i| ≥ s) ≤ 4 exp(-s^2 / (2 |y|^2))`. (The exact law gives `exp(-s^2 / |y|^2)`; this
weaker form comes from four one-sided real tails.) -/
theorem complex_tail (y : ι → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    (gaussMeasure ι).real {ω | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      ≤ 4 * Real.exp (-s ^ 2 / (2 * ∑ i, ‖y i‖ ^ 2)) := by
  classical
  set μ := gaussMeasure ι with hμ
  set ε : ℝ := s / Real.sqrt 2 with hε
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hε0 : 0 ≤ ε := div_nonneg hs hsqrt.le
  have hε2 : ε ^ 2 = s ^ 2 / 2 := by
    rw [hε, div_pow, Real.sq_sqrt (by norm_num)]
  -- coefficient vectors
  let cRe : ι ⊕ ι → ℝ := Sum.elim (fun i => (y i).re) (fun i => -(y i).im)
  let cIm : ι ⊕ ι → ℝ := Sum.elim (fun i => (y i).im) (fun i => (y i).re)
  have hRe : ∀ ω : ι ⊕ ι → ℝ, (∑ i, alphaOf ω i * y i).re = ∑ k, cRe k * ω k := by
    intro ω
    rw [Complex.re_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [alphaOf, cRe, Complex.mul_re]; ring
  have hIm : ∀ ω : ι ⊕ ι → ℝ, (∑ i, alphaOf ω i * y i).im = ∑ k, cIm k * ω k := by
    intro ω
    rw [Complex.im_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [alphaOf, cIm, Complex.mul_im]; ring
  have hnormRe : ∑ k, cRe k ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [cRe, Sum.elim_inl, Sum.elim_inr]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnormIm : ∑ k, cIm k ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [cIm, Sum.elim_inl, Sum.elim_inr]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  -- four one-sided tails
  have tail : ∀ c : ι ⊕ ι → ℝ, ∑ k, c k ^ 2 = ∑ i, ‖y i‖ ^ 2 →
      μ.real {ω | ε ≤ ∑ k, c k * ω k} ≤ Real.exp (-s ^ 2 / (2 * ∑ i, ‖y i‖ ^ 2)) := by
    intro c hc
    have h := gaussian_linear_tail (κ := ι ⊕ ι) (1 / 2) c hε0
    rw [hc, hε2] at h
    refine le_trans h (le_of_eq ?_)
    congr 1
    push_cast
    by_cases hN : ∑ i, ‖y i‖ ^ 2 = 0
    · rw [hN]; simp
    · field_simp
  have hneg : ∀ c : ι ⊕ ι → ℝ, (fun k => -c k) = fun k => -c k := fun _ => rfl
  have t1 := tail cRe hnormRe
  have t2 := tail (fun k => -cRe k) (by simpa using hnormRe)
  have t3 := tail cIm hnormIm
  have t4 := tail (fun k => -cIm k) (by simpa using hnormIm)
  have hsub : {ω : ι ⊕ ι → ℝ | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      ⊆ (({ω | ε ≤ ∑ k, cRe k * ω k} ∪ {ω | ε ≤ ∑ k, (-cRe k) * ω k})
        ∪ {ω | ε ≤ ∑ k, cIm k * ω k}) ∪ {ω | ε ≤ ∑ k, (-cIm k) * ω k} := by
    intro ω hω
    have hω' : s ≤ ‖∑ i, alphaOf ω i * y i‖ := hω
    set Z := ∑ i, alphaOf ω i * y i with hZ
    have hsq : s ^ 2 ≤ Z.re ^ 2 + Z.im ^ 2 := by
      have h1 : s ^ 2 ≤ ‖Z‖ ^ 2 := pow_le_pow_left₀ hs hω' 2
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith
    have hneg1 : ∑ k, (-cRe k) * ω k = -Z.re := by
      rw [hRe ω, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
    have hneg2 : ∑ k, (-cIm k) * ω k = -Z.im := by
      rw [hIm ω, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rw [← hRe ω, ← hIm ω, hneg1, hneg2]
    by_contra hnot
    simp only [not_or, not_le] at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    have hre : Z.re ^ 2 < ε ^ 2 := sq_lt_sq' (by linarith) h1
    have him : Z.im ^ 2 < ε ^ 2 := sq_lt_sq' (by linarith) h3
    rw [hε2] at hre him
    linarith
  have hfin : ∀ S : Set (ι ⊕ ι → ℝ), μ S ≠ ⊤ := fun S => measure_ne_top _ _
  calc μ.real {ω | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      ≤ μ.real ((({ω | ε ≤ ∑ k, cRe k * ω k} ∪ {ω | ε ≤ ∑ k, (-cRe k) * ω k})
        ∪ {ω | ε ≤ ∑ k, cIm k * ω k}) ∪ {ω | ε ≤ ∑ k, (-cIm k) * ω k}) :=
        measureReal_mono hsub (hfin _)
    _ ≤ μ.real {ω | ε ≤ ∑ k, cRe k * ω k} + μ.real {ω | ε ≤ ∑ k, (-cRe k) * ω k}
        + μ.real {ω | ε ≤ ∑ k, cIm k * ω k} + μ.real {ω | ε ≤ ∑ k, (-cIm k) * ω k} := by
        refine le_trans (measureReal_union_le _ _) ?_
        gcongr
        refine le_trans (measureReal_union_le _ _) ?_
        gcongr
        exact measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-s ^ 2 / (2 * ∑ i, ‖y i‖ ^ 2)) := by linarith

end SP360P

open scoped NNReal

namespace SP360H

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_8
variable {κ : Type} [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- The standard product Gaussian with variance `v` per coordinate. -/
abbrev gpi (κ : Type) [Fintype κ] (v : ℝ≥0) : Measure (κ → ℝ) :=
  Measure.pi (fun _ : κ => gaussianReal 0 v)

private theorem wm__gh_jkivilin_536f7510_8 : True := trivial

theorem hasLaw_eval (v : ℝ≥0) (k : κ) :
    HasLaw (fun ω : κ → ℝ => ω k) (gaussianReal 0 v) (gpi κ v) :=
  ⟨(measurable_pi_apply k).aemeasurable,
    (measurePreserving_eval (fun _ : κ => gaussianReal 0 v) k).map_eq⟩

theorem indep_eval (v : ℝ≥0) : iIndepFun (fun (k : κ) (ω : κ → ℝ) => ω k) (gpi κ v) :=
  iIndepFun_pi (X := fun _ y => y) (fun _ => measurable_id.aemeasurable)

theorem gauss_id (v : ℝ≥0) : HasGaussianLaw (fun ω : κ → ℝ => ω) (gpi κ v) :=
  iIndepFun.hasGaussianLaw (X := fun (k : κ) (ω : κ → ℝ) => ω k)
    (fun k => (hasLaw_eval v k).hasGaussianLaw) (indep_eval v)

theorem memLp_eval (v : ℝ≥0) (k : κ) : MemLp (fun ω : κ → ℝ => ω k) 2 (gpi κ v) :=
  (hasLaw_eval v k).hasGaussianLaw.memLp_two

theorem cov_eval (v : ℝ≥0) (k l : κ) :
    cov[fun ω : κ → ℝ => ω k, fun ω : κ → ℝ => ω l; gpi κ v] = if k = l then (v : ℝ) else 0 := by
  classical
  by_cases h : k = l
  · subst h
    rw [if_pos rfl, covariance_self (memLp_eval v k).aemeasurable]
    have := variance_map (μ := gpi κ v) (X := fun x : ℝ => x) (Y := fun ω : κ → ℝ => ω k)
      measurable_id.aemeasurable (measurable_pi_apply k).aemeasurable
    rw [(hasLaw_eval v k).map_eq, variance_fun_id_gaussianReal] at this
    rw [this]; rfl
  · rw [if_neg h]
    exact ((indep_eval v).indepFun h).covariance_eq_zero (memLp_eval v k) (memLp_eval v l)

/-- Covariance of two linear functionals. -/
theorem cov_lin (v : ℝ≥0) (c d : κ → ℝ) :
    cov[fun ω : κ → ℝ => ∑ k, c k * ω k, fun ω : κ → ℝ => ∑ k, d k * ω k; gpi κ v]
      = v * ∑ k, c k * d k := by
  classical
  rw [covariance_fun_sum_fun_sum (fun k => (memLp_eval v k).const_mul (c k))
    (fun k => (memLp_eval v k).const_mul (d k))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_eq_single k]
  · rw [covariance_const_mul_left, covariance_const_mul_right, cov_eval, if_pos rfl]; ring
  · intro l _ hl
    rw [covariance_const_mul_left, covariance_const_mul_right, cov_eval, if_neg (Ne.symm hl)]
    ring
  · intro h; exact absurd (Finset.mem_univ k) h

/-- The mean of a linear functional is zero. -/
theorem mean_lin (v : ℝ≥0) (c : κ → ℝ) : ∫ ω, (∑ k, c k * ω k) ∂(gpi κ v) = 0 := by
  rw [integral_finsetSum _ (fun k _ => ((memLp_eval v k).integrable one_le_two).const_mul (c k))]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [integral_const_mul]
  have h := (hasLaw_eval (κ := κ) v k).integral_eq
  rw [integral_id_gaussianReal] at h
  rw [h, mul_zero]

/-- The variance of a linear functional. -/
theorem var_lin (v : ℝ≥0) (c : κ → ℝ) :
    Var[fun ω : κ → ℝ => ∑ k, c k * ω k; gpi κ v] = v * ∑ k, c k ^ 2 := by
  have hm : AEMeasurable (fun ω : κ → ℝ => ∑ k, c k * ω k) (gpi κ v) :=
    (Finset.measurable_sum _ (fun k _ =>
      (measurable_const (a := c k)).mul (measurable_pi_apply k))).aemeasurable
  rw [← covariance_self hm, cov_lin]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- A pair of linear functionals is jointly Gaussian. -/
theorem gauss_pair (v : ℝ≥0) (c d : κ → ℝ) :
    HasGaussianLaw (fun ω : κ → ℝ => (∑ k, c k * ω k, ∑ k, d k * ω k)) (gpi κ v) := by
  let Lc : (κ → ℝ) →L[ℝ] ℝ := ∑ k, c k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k
  let Ld : (κ → ℝ) →L[ℝ] ℝ := ∑ k, d k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k
  have h := (gauss_id (κ := κ) v).map_fun (Lc.prod Ld)
  have heq : (fun ω : κ → ℝ => (Lc.prod Ld) ω)
      = fun ω : κ → ℝ => (∑ k, c k * ω k, ∑ k, d k * ω k) := by
    funext ω
    simp [Lc, Ld]
  rw [heq] at h
  exact h

/-- The law of a linear functional with `∑ c_k^2 = 1` is `N(0, v)`. -/
theorem law_lin (v : ℝ≥0) (c : κ → ℝ) (hc : ∑ k, c k ^ 2 = 1) :
    (gpi κ v).map (fun ω : κ → ℝ => ∑ k, c k * ω k) = gaussianReal 0 v := by
  have hg : HasGaussianLaw (fun ω : κ → ℝ => ∑ k, c k * ω k) (gpi κ v) := (gauss_pair v c c).fst
  rw [hg.map_eq_gaussianReal, mean_lin, var_lin, hc, mul_one]
  simp

/-- Orthogonal linear functionals are independent. -/
theorem indep_lin (v : ℝ≥0) (c d : κ → ℝ) (hcd : ∑ k, c k * d k = 0) :
    IndepFun (fun ω : κ → ℝ => ∑ k, c k * ω k) (fun ω : κ → ℝ => ∑ k, d k * ω k) (gpi κ v) :=
  (gauss_pair v c d).indepFun_of_covariance_eq_zero (by rw [cov_lin, hcd, mul_zero])

/-- A centred Gaussian of variance `v > 0` lies in `(-h, h)` with probability at most
`2 h / sqrt(2 π v)`. -/
theorem gauss_interval (v : ℝ≥0) (hv : v ≠ 0) {h : ℝ} (hh : 0 ≤ h) :
    (gaussianReal 0 v).real (Set.Ioo (-h) h) ≤ 2 * h / Real.sqrt (2 * Real.pi * v) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hsq : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo
      (fun x _ => gaussianPDFReal_nonneg 0 v x))]
  have hbound : ∀ x ∈ Set.Ioo (-h) h, ‖gaussianPDFReal 0 v x‖ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    intro x _
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x), gaussianPDFReal]
    have : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith [sq_nonneg (x - 0)]
    calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * v))
        ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hsq.le)
      _ = (Real.sqrt (2 * Real.pi * v))⁻¹ := mul_one _
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioo (-h) h)
    (f := gaussianPDFReal 0 v) (by simp) hbound
  have h2 : (volume : Measure ℝ).real (Set.Ioo (-h) h) = 2 * h := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  rw [h2] at h1
  have h3 : ∫ x in Set.Ioo (-h) h, gaussianPDFReal 0 v x
      ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * (2 * h) :=
    le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact h1)
  calc ∫ x in Set.Ioo (-h) h, gaussianPDFReal 0 v x
      ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * (2 * h) := h3
    _ = 2 * h / Real.sqrt (2 * Real.pi * v) := by rw [div_eq_mul_inv]; ring

end SP360H

namespace SP360C

open SP360P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### U4: the union bound for the event E_U -/

section EU

variable (q : ℕ) [NeZero q]

theorem H_sub (α u v : ι → ℂ) :
    H q α u - H q α v = ∑ i, α i * (Jq q (u i) - Jq q (v i)) := by
  unfold H
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem Jq_diff_nsq (u v : ι → ℂ) :
    ∑ i, ‖Jq q (u i) - Jq q (v i)‖ ^ 2 ≤ (1 + 2 * (q : ℝ)) ^ 2 * nsq (u - v) := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h := Jq_lipschitz q (u i) (v i)
  have h0 : 0 ≤ ‖Jq q (u i) - Jq q (v i)‖ := norm_nonneg _
  have := pow_le_pow_left₀ h0 h 2
  rw [mul_pow] at this
  simpa using this

/-- One perturbation: if `|u - v|^2 ≤ η2` and `0 < s`, then
`P(|H(u) - H(v)| ≥ s) ≤ 4 exp(-s^2 / (2 (1+2q)^2 η2))`. -/
theorem EU_one (u v : ι → ℂ) {η2 s : ℝ} (hη : 0 < η2) (hs : 0 < s) (hclose : nsq (u - v) ≤ η2) :
    (gaussMeasure ι).real {ω | s ≤ ‖H q (alphaOf ω) u - H q (alphaOf ω) v‖}
      ≤ 4 * Real.exp (-s ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))) := by
  set N : ℝ := ∑ i, ‖Jq q (u i) - Jq q (v i)‖ ^ 2 with hN
  have hNle : N ≤ (1 + 2 * (q : ℝ)) ^ 2 * η2 :=
    le_trans (Jq_diff_nsq q u v) (mul_le_mul_of_nonneg_left hclose (sq_nonneg _))
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hM : 0 < (1 + 2 * (q : ℝ)) ^ 2 * η2 := by positivity
  have hset : {ω : ι ⊕ ι → ℝ | s ≤ ‖H q (alphaOf ω) u - H q (alphaOf ω) v‖}
      = {ω | s ≤ ‖∑ i, alphaOf ω i * (Jq q (u i) - Jq q (v i))‖} := by
    ext ω; simp only [Set.mem_setOf_eq, H_sub]
  rw [hset]
  by_cases hNz : N = 0
  · -- all coefficients vanish: the event is empty
    have hy : ∀ i, Jq q (u i) - Jq q (v i) = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 hNz i
        (Finset.mem_univ i)
      simpa using this
    have hempty : {ω : ι ⊕ ι → ℝ | s ≤ ‖∑ i, alphaOf ω i * (Jq q (u i) - Jq q (v i))‖} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      simp [hy, hs]
    rw [hempty]; simp
    positivity
  · have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNz)
    refine le_trans (complex_tail (fun i => Jq q (u i) - Jq q (v i)) hs.le) ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.2
    rw [← hN]
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hs2 (by positivity) (by linarith)

open Classical in
/-- **U4, the union bound.** For a finite family `u a`, `a ∈ T`, of vectors with
`|u a - v|^2 ≤ η2`: `P(∃ a ∈ T, |H(u a) - H(v)| ≥ s) ≤ |T| · 4 exp(-s^2 / (2 (1+2q)^2 η2))`. -/
theorem EU_union {T : Type} (S : Finset T) (u : T → ι → ℂ) (v : ι → ℂ) {η2 s : ℝ} (hη : 0 < η2)
    (hs : 0 < s) (hclose : ∀ a ∈ S, nsq (u a - v) ≤ η2) :
    (gaussMeasure ι).real {ω | ∃ a ∈ S, s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      ≤ S.card * (4 * Real.exp (-s ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2)))) := by
  have hset : {ω : ι ⊕ ι → ℝ | ∃ a ∈ S, s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      = ⋃ a ∈ S, {ω | s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖} := by
    ext ω; simp
  rw [hset]
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  calc ∑ a ∈ S, (gaussMeasure ι).real {ω | s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      ≤ ∑ _a ∈ S, 4 * Real.exp (-s ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))) :=
        Finset.sum_le_sum (fun a ha => EU_one q (u a) v hη hs (hclose a ha))
    _ = S.card * (4 * Real.exp (-s ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end EU

/-! ### F: the assembly. Part 1, the deterministic inclusion -/

section Final

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q]

/-- An explicit phase for `H(v)`: `exp(-i arg H / q)`. Measurable in `α`. -/
def gammaExp (α v : ι → ℂ) : ℂ :=
  Complex.exp (((-Complex.arg (H q α v) / q : ℝ) : ℂ) * Complex.I)

theorem gammaExp_norm (α v : ι → ℂ) : ‖gammaExp q α v‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem gammaExp_pow (α v : ι → ℂ) :
    gammaExp q α v ^ q * H q α v = ((‖H q α v‖ : ℝ) : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold gammaExp
  have hz' := Complex.norm_mul_exp_arg_mul_I (H q α v)
  set z := H q α v with hz
  set θ : ℝ := Complex.arg z with hθ
  set n : ℝ := ‖z‖ with hn
  rw [← Complex.exp_nat_mul]
  conv_lhs => rw [← hz']
  rw [mul_comm, mul_assoc, ← Complex.exp_add]
  have : (θ : ℂ) * Complex.I + (q : ℂ) * (((-θ / q : ℝ) : ℂ) * Complex.I) = 0 := by
    push_cast; field_simp; ring
  rw [this, Complex.exp_zero, mul_one]

open Classical in
/-- The perturbations on at most `L` edges. -/
def Pert (L : ℕ) : Finset (QLab ι q) :=
  univ.filter (fun a => Anti q a ∧ (suppQ G q a).card ≤ L)

/-- The aligned multiple of the decoder's selected maximiser for `c + a`. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_9
def uSel [Nonempty ι] (L : ℕ) (c : QLab ι q) (v : ι → ℂ) (a : QLab ι q) : ι → ℂ :=
  alignPhase v (endsQ G q a) (Wsel G q L (addL q c a)) • Wsel G q L (addL q c a)

open Classical in
/-- The boundary coordinates: `e_i γ v_i` is not at least `β` inside any sector. -/
def BndSet (α e v : ι → ℂ) (β : ℝ) : Finset ι :=
  univ.filter (fun i => ¬ ∃ k : ℕ,
    |Complex.arg (e i * (gammaExp q α v * v i) * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β)

/-- The three events of Theorem B for one `(α, e)`: `E_H` with threshold `h0`, `E_U` over the
perturbations on at most `L` edges, `E_B` with the count bound `pt n`. -/
def GoodEvent [Nonempty ι] (L : ℕ) (c : QLab ι q) (v : ι → ℂ) (h0 β pt : ℝ) (α e : ι → ℂ) : Prop :=
  h0 ≤ ‖H q α v‖ ∧
  (∀ a ∈ Pert G q L, ‖H q α (uSel G q L c v a) - H q α v‖ < h0 * Real.sin (q * β / 2)) ∧
  ((BndSet q α e v β).card : ℝ) < pt * (Fintype.card ι : ℝ)

/-- **F, part 1.** On the three events, `c` is `L`-good for the decoder of (B1)-(B4).
Condition (D) appears with the boundary count replaced by its bound `pt n`
(`pt = q β / π + t0` in the by-hand statement). -/
theorem good_of_events [Nonempty ι] (hq : 3 ≤ q) {L : ℕ} {α e : ι → ℂ} (he : ∀ i, e i ≠ 0)
    {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ eps0 β h0 pt : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ)
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + pt * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20)
    (hgood : GoodEvent G q L c v h0 β pt α e) :
    LGoodQ G q L (phaseDecoder G q L α e) c := by
  classical
  obtain ⟨hEH, hEU, hEB⟩ := hgood
  have hHpos : 0 < ‖H q α v‖ := lt_of_lt_of_le hh0 hEH
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hsin : 0 ≤ Real.sin (q * β / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have := mul_le_mul_of_nonneg_left hβ hqpos.le
    rw [mul_div_cancel₀ _ hqpos.ne'] at this
    linarith [Real.pi_pos]
  refine theoremB_phaseDecoder G q hq he hc hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ heps hβ0 hβ
    (gammaExp_norm q α v) hHpos (gammaExp_pow q α v) ?_ (BndSet q α e v β) ?_ ?_
  · intro a ha hsupp
    have hmem : a ∈ Pert G q L := by
      unfold Pert; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hsupp⟩
    have h1 := hEU a hmem
    have h2 : h0 * Real.sin (q * β / 2) ≤ ‖H q α v‖ * Real.sin (q * β / 2) :=
      mul_le_mul_of_nonneg_right hEH hsin
    exact lt_of_lt_of_le h1 h2
  · intro i hi
    unfold BndSet at hi
    by_contra hno
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hno⟩)
  · linarith

/-! ### F, part 2: the probability of the complement of the three events -/

theorem alphaOf_eq (x : ι ⊕ ι → ℝ) (i : ι) :
    alphaOf x i = (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [alphaOf]

private theorem wm__gh_jkivilin_536f7510_9 : True := trivial

theorem measurable_alphaOf_apply (i : ι) : Measurable (fun x : ι ⊕ ι → ℝ => alphaOf x i) := by
  have : (fun x : ι ⊕ ι → ℝ => alphaOf x i)
      = fun x => (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I := by
    funext x; exact alphaOf_eq x i
  rw [this]
  fun_prop

theorem measurable_H (u : ι → ℂ) : Measurable (fun x : ι ⊕ ι → ℝ => H q (alphaOf x) u) := by
  unfold H
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact (measurable_alphaOf_apply i).mul_const _

theorem measurable_gammaExp (v : ι → ℂ) :
    Measurable (fun x : ι ⊕ ι → ℝ => gammaExp q (alphaOf x) v) := by
  unfold gammaExp
  have h1 : Measurable (fun x : ι ⊕ ι → ℝ => Complex.arg (H q (alphaOf x) v)) :=
    Complex.measurable_arg.comp (measurable_H q v)
  have h2 : Measurable (fun x : ι ⊕ ι → ℝ => ((-Complex.arg (H q (alphaOf x) v) / q : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp ((h1.neg).div_const _)
  exact Complex.measurable_exp.comp (h2.mul_const _)

/-- The probability space of Theorem B: Gaussian `α` and independent offsets with law `ν`. -/
def probB {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) : Measure ((ι ⊕ ι → ℝ) × (ι → Θ)) :=
  (gaussMeasure ι).prod (Measure.pi (fun _ : ι => ν))

open Classical in
/-- **Theorem B, the probability bound.** Hypotheses stated explicitly and NOT proved here:
`hSB` (small ball: `P(|H(v)| < h0) ≤ pH`) and `hARC` (for every fixed `u`, one offset puts `e u`
within `β` of a sector boundary with probability at most `p`). `hclose` is supplied by
`aligned_close`. `S`, `u` is any finite family covering the vectors `uSel a`, `a ∈ Pert`
(`hcov`). Conclusion: the complement of the three events has probability at most
`pH + #S · 4 exp(-(h0 sin(q β/2))^2 / (2 (1+2q)^2 η2)) + exp(-2 n t0^2)`. -/
theorem prob_bound [Nonempty ι] {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (ee : Θ → ℂ) (hee : Measurable ee)
    (L : ℕ) (c : QLab ι q) (v : ι → ℂ) {h0 β p t0 pH η2 : ℝ}
    (hh0 : 0 < h0) (hsin : 0 < Real.sin (q * β / 2)) (ht0 : 0 ≤ t0) (hη : 0 < η2) (hpH : 0 ≤ pH)
    (hSB : (gaussMeasure ι).real {x | ‖H q (alphaOf x) v‖ < h0} ≤ pH)
    {T : Type} (S : Finset T) (u : T → ι → ℂ)
    (hcov : ∀ a ∈ Pert G q L, ∃ t ∈ S, uSel G q L c v a = u t)
    (hclose : ∀ t ∈ S, nsq (u t - v) ≤ η2)
    (hARC : ∀ u : ℂ, ν.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (ee θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ p) :
    probB ν {ω | ¬ GoodEvent G q L c v h0 β (p + t0) (alphaOf ω.1) (fun i => ee (ω.2 i))}
      ≤ ENNReal.ofReal (pH + S.card *
          (4 * Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))))
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) := by
  set μ := gaussMeasure ι with hμ
  set πν := Measure.pi (fun _ : ι => ν) with hπ
  set s := h0 * Real.sin (q * β / 2) with hs
  have hspos : 0 < s := mul_pos hh0 hsin
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  -- the three bad sets
  set A1 : Set (ι ⊕ ι → ℝ) := {x | ‖H q (alphaOf x) v‖ < h0} with hA1
  set A2 : Set (ι ⊕ ι → ℝ) :=
    {x | ∃ t ∈ S, s ≤ ‖H q (alphaOf x) (u t) - H q (alphaOf x) v‖} with hA2
  let bad : ι → (ι ⊕ ι → ℝ) × (ι → Θ) → Prop := fun i ω => ¬ ∃ k : ℕ,
    |Complex.arg (ee (ω.2 i) * (gammaExp q (alphaOf ω.1) v * v i) * (zeta q)⁻¹ ^ k)|
      ≤ Real.pi / q - β
  set B3 : Set ((ι ⊕ ι → ℝ) × (ι → Θ)) :=
    {ω | (p + t0) * n ≤ ∑ i, (if bad i ω then (1 : ℝ) else 0)} with hB3
  have hcardB : ∀ ω : (ι ⊕ ι → ℝ) × (ι → Θ),
      ((BndSet q (alphaOf ω.1) (fun i => ee (ω.2 i)) v β).card : ℝ)
        = ∑ i, (if bad i ω then (1 : ℝ) else 0) := by
    intro ω
    unfold BndSet
    rw [Finset.card_filter]
    push_cast
    rfl
  have hsub : {ω : (ι ⊕ ι → ℝ) × (ι → Θ) |
      ¬ GoodEvent G q L c v h0 β (p + t0) (alphaOf ω.1) (fun i => ee (ω.2 i))}
      ⊆ (A1 ×ˢ Set.univ ∪ A2 ×ˢ Set.univ) ∪ B3 := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    apply hω
    refine ⟨not_lt.1 h1, ?_, ?_⟩
    · intro a ha
      by_contra hge
      obtain ⟨t, ht, htu⟩ := hcov a ha
      rw [htu] at hge
      exact h2 ⟨t, ht, not_lt.1 hge⟩
    · rw [hcardB ω]
      exact not_le.1 h3
  -- measurability of B3
  have hbadm : ∀ i, MeasurableSet {ω : (ι ⊕ ι → ℝ) × (ι → Θ) | bad i ω} := by
    intro i
    have hF : ∀ k : ℕ, Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) =>
        |Complex.arg (ee (ω.2 i) * (gammaExp q (alphaOf ω.1) v * v i) * (zeta q)⁻¹ ^ k)|) := by
      intro k
      have h1 : Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) => ee (ω.2 i)) :=
        hee.comp ((measurable_pi_apply i).comp measurable_snd)
      have h2 : Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) => gammaExp q (alphaOf ω.1) v) :=
        (measurable_gammaExp q v).comp measurable_fst
      exact (Complex.measurable_arg.comp ((h1.mul (h2.mul_const _)).mul_const _)).abs
    have : {ω : (ι ⊕ ι → ℝ) × (ι → Θ) | bad i ω}
        = ⋂ k : ℕ, {ω | Real.pi / q - β
          < |Complex.arg (ee (ω.2 i) * (gammaExp q (alphaOf ω.1) v * v i) * (zeta q)⁻¹ ^ k)|} := by
      ext ω
      simp only [bad, Set.mem_setOf_eq, Set.mem_iInter, not_exists, not_le]
    rw [this]
    exact MeasurableSet.iInter (fun k => measurableSet_lt measurable_const (hF k))
  have hB3m : MeasurableSet B3 := by
    have hsum : Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) =>
        ∑ i, (if bad i ω then (1 : ℝ) else 0)) :=
      Finset.measurable_sum _ (fun i _ =>
        Measurable.ite (hbadm i) measurable_const measurable_const)
    exact measurableSet_le measurable_const hsum
  -- the three bounds
  have b1 : probB ν (A1 ×ˢ Set.univ) ≤ ENNReal.ofReal pH := by
    unfold probB
    rw [Measure.prod_prod, measure_univ, mul_one, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hSB
  have b2 : probB ν (A2 ×ˢ Set.univ) ≤ ENNReal.ofReal (S.card *
      (4 * Real.exp (-s ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))))) := by
    unfold probB
    rw [Measure.prod_prod, measure_univ, mul_one, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (EU_union q S u v hη hspos hclose)
  have b3 : probB ν B3 ≤ ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) := by
    unfold probB
    refine le_trans (Measure.prod_apply_le hB3m) ?_
    have hsec : ∀ x : ι ⊕ ι → ℝ, πν (Prod.mk x ⁻¹' B3)
        ≤ ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) := by
      intro x
      let Bx : ι → Set Θ := fun i => {θ | ¬ ∃ k : ℕ,
        |Complex.arg (ee θ * (gammaExp q (alphaOf x) v * v i) * (zeta q)⁻¹ ^ k)|
          ≤ Real.pi / q - β}
      have hBxm : ∀ i, MeasurableSet (Bx i) := by
        intro i
        have : Bx i = ⋂ k : ℕ, {θ | Real.pi / q - β
            < |Complex.arg (ee θ * (gammaExp q (alphaOf x) v * v i) * (zeta q)⁻¹ ^ k)|} := by
          ext θ
          simp only [Bx, Set.mem_setOf_eq, Set.mem_iInter, not_exists, not_le]
        rw [this]
        exact MeasurableSet.iInter (fun k => measurableSet_lt measurable_const
          (Complex.measurable_arg.comp ((hee.mul_const _).mul_const _)).abs)
      have hct := count_tail (fun _ : ι => ν) Bx hBxm p t0
        (fun i => hARC (gammaExp q (alphaOf x) v * v i)) ht0
      have hseceq : Prod.mk x ⁻¹' B3 = {θ : ι → Θ | (p + t0) * (Fintype.card ι : ℝ)
          ≤ ∑ i, (Bx i).indicator (fun _ => (1 : ℝ)) (θ i)} := by
        ext θ
        simp only [Set.mem_preimage, hB3, Set.mem_setOf_eq, hn]
        have : ∀ i, (if bad i (x, θ) then (1 : ℝ) else 0)
            = (Bx i).indicator (fun _ => (1 : ℝ)) (θ i) := by
          intro i
          by_cases hb : bad i (x, θ)
          · rw [if_pos hb, Set.indicator_of_mem (show θ i ∈ Bx i from hb)]
          · rw [if_neg hb, Set.indicator_of_notMem (show θ i ∉ Bx i from hb)]
        rw [Finset.sum_congr rfl (fun i _ => this i)]
      rw [hseceq, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hct
    calc ∫⁻ x, πν (Prod.mk x ⁻¹' B3) ∂μ
        ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) ∂μ := lintegral_mono hsec
      _ = ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) := by
          rw [lintegral_const, measure_univ, mul_one]
  -- sum up
  have hpos2 : 0 ≤ (S.card : ℝ) *
      (4 * Real.exp (-s ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2)))) := by positivity
  calc probB ν {ω | ¬ GoodEvent G q L c v h0 β (p + t0) (alphaOf ω.1) (fun i => ee (ω.2 i))}
      ≤ probB ν ((A1 ×ˢ Set.univ ∪ A2 ×ˢ Set.univ) ∪ B3) := measure_mono hsub
    _ ≤ probB ν (A1 ×ˢ Set.univ) + probB ν (A2 ×ˢ Set.univ) + probB ν B3 :=
        le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal pH + ENNReal.ofReal (S.card *
          (4 * Real.exp (-s ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2)))))
        + ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) := add_le_add (add_le_add b1 b2) b3
    _ = ENNReal.ofReal (pH + S.card *
          (4 * Real.exp (-s ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))))
        + Real.exp (-2 * n * t0 ^ 2)) := by
        rw [ENNReal.ofReal_add (add_nonneg hpH hpos2) (Real.exp_pos _).le,
          ENNReal.ofReal_add hpH hpos2]

open Classical in
/-- **Theorem B.** For the decoder of (B1)-(B4), a labeling `c` satisfying the spectral hypotheses
and condition (D) with boundary fraction `p + t0`:
`P*(c is not L-good) ≤ pH + #S · 4 exp(-(h0 sin(q β/2))^2 / (2 (1+2q)^2 η2)) + exp(-2 n t0^2)`,
where `η2 ≥ 2 ρ' E0 + 2 sqrt(mu E0 / lam1)` and `S`, `u` is any finite family that is exactly the
set of vectors `uSel a`, `a ∈ Pert` (`hcov`, `hcov'`); `S = Pert`, `u = uSel` is one choice. The probability is over Gaussian `α` and independent
offsets with law `ν`. Two hypotheses are assumed and not proved here: `hSB` (small ball for `H(v)`)
and `hARC` (the arc bound for one offset). -/
theorem theoremB_prob [Nonempty ι] (hq : 3 ≤ q) {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (ee : Θ → ℂ) (hee : Measurable ee) (hee0 : ∀ θ, ee θ ≠ 0)
    {L : ℕ} {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_10
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ ρ' eps0 β h0 p t0 pH η2 : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (hρ'1 : 1 ≤ ρ' * lam1) (hρ'2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ' : 0 ≤ ρ')
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0) (ht0 : 0 ≤ t0)
    (hpH : 0 ≤ pH) (hη : 0 < η2)
    (hη2 : 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (p + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20)
    (hp : 0 ≤ p)
    (hSB : (gaussMeasure ι).real {x | ‖H q (alphaOf x) v‖ < h0} ≤ pH)
    (hARC : ∀ u : ℂ, ν.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (ee θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ p)
    {T : Type} (S : Finset T) (u : T → ι → ℂ)
    (hcov : ∀ a ∈ Pert G q L, ∃ t ∈ S, uSel G q L c v a = u t)
    (hcov' : ∀ t ∈ S, ∃ a ∈ Pert G q L, u t = uSel G q L c v a) :
    probB ν {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => ee (ω.2 i))) c}
      ≤ ENNReal.ofReal (pH + S.card *
          (4 * Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))))
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have : Nonempty ι := ⟨i0⟩
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hD : 0 ≤ Delta :=
    le_trans (Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)) (hdeg i0)
  have hmu : 0 ≤ mu := le_trans (mass_nonneg ∅ v) (hflat ∅ (by simp))
  have hgap : lam2 < lam1 := by
    by_contra h
    have : lam1 - lam2 ≤ 0 := by linarith [not_lt.1 h]
    nlinarith
  have hpiq : Real.pi / q ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hq3
  have hsinb : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hqβ : (q : ℝ) * β ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_left hβ hqpos.le
    rwa [mul_div_cancel₀ _ hqpos.ne'] at this
  have hsin : 0 < Real.sin (q * β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hn0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have Sp : Spectral (phaseAdj G q c) v lam1 lam2 Delta mu L :=
    { herm := phaseAdj_herm G q hc, unit := hv1, eig := hv, pos := hlam, gap := hgap, deg := hD,
      low := phaseAdj_low G q c Delta hdeg, top := htop, flat := hflat,
      small := small_of_condD hv1 hlam hD hmu hρ1 hρ heps
        (mul_nonneg (add_nonneg hp ht0) hn0) hsinb hcond }
  have hclose : ∀ t ∈ S, nsq (u t - v) ≤ η2 := by
    intro t ht
    obtain ⟨a, ha, hta⟩ := hcov' t ht
    rw [hta]
    obtain ⟨_, haA, hasupp⟩ := Finset.mem_filter.1 ha
    have hI : (endsQ G q a).card ≤ 2 * L := le_trans (endsQ_card G q a) (by omega)
    exact le_trans (aligned_close Sp hρ'1 hρ'2 hρ' hI
      (fun i j h => phaseAdj_agree G q c haA i j h) (Wsel_max G q L (addL q c a))) hη2
  refine le_trans (measure_mono ?_)
    (prob_bound G q ν ee hee L c v hh0 hsin ht0 hη hpH hSB S u hcov hclose hARC)
  intro ω hω hgood
  exact hω (good_of_events G q hq (fun i => hee0 _) hc hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ
    heps hβ0 hβ hh0 hcond hgood)

/-! ### U5: the count. `uSel a` depends only on the edge values of `a`, and the perturbations on
at most `L` edges are covered by `(1 + 2 m q)^L` codes (`2m` = number of ordered adjacent pairs) -/

theorem choose_congr {α : Type} {p p' : α → Prop} (h : p = p') (hp : ∃ x, p x) (hp' : ∃ x, p' x) :
    Classical.choose hp = Classical.choose hp' := by
  subst h; rfl

/-- `Wsel` depends only on the values of the labeling on adjacent pairs. -/
theorem Wsel_edge_congr [Nonempty ι] (L : ℕ) {c c' : QLab ι q}
    (h : ∀ i j, G.Adj i j → c i j = c' i j) : Wsel G q L c = Wsel G q L c' := by
  have hq : Quotient.mk (gaugeSetoidQ G q) c = Quotient.mk (gaugeSetoidQ G q) c' :=
    Quotient.sound (show (gaugeSetoidQ G q).r _ _ from
      ⟨fun _ => 0, fun i j hadj => by rw [← h i j hadj]; simp⟩)
  have hg : gaugeOfQ G q c = gaugeOfQ G q c' := by
    unfold gaugeOfQ
    apply choose_congr
    funext g
    apply propext
    rw [hq]
    constructor
    · intro hc i j hadj; rw [← h i j hadj]; exact hc i j hadj
    · intro hc i j hadj; rw [h i j hadj]; exact hc i j hadj
  unfold Wsel
  rw [hq, hg]

private theorem wm__gh_jkivilin_536f7510_10 : True := trivial

theorem endsQ_edge_congr {a a' : QLab ι q} (h : ∀ i j, G.Adj i j → a i j = a' i j) :
    endsQ G q a = endsQ G q a' := by
  classical
  unfold endsQ
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hadj, hne⟩; exact ⟨j, hadj, by rw [← h i j hadj]; exact hne⟩
  · rintro ⟨j, hadj, hne⟩; exact ⟨j, hadj, by rw [h i j hadj]; exact hne⟩

theorem uSel_edge_congr [Nonempty ι] (L : ℕ) (c : QLab ι q) (v : ι → ℂ) {a a' : QLab ι q}
    (h : ∀ i j, G.Adj i j → a i j = a' i j) : uSel G q L c v a = uSel G q L c v a' := by
  unfold uSel
  rw [endsQ_edge_congr G q h,
    Wsel_edge_congr G q L (c := addL q c a) (c' := addL q c a')
      (fun i j hadj => by simp [addL, h i j hadj])]

/-- Ordered adjacent pairs. -/
abbrev OPair := {p : ι × ι // G.Adj p.1 p.2}

/-- One entry of a code: nothing, or an ordered adjacent pair with a value. -/
def codeTerm (o : Option (OPair G × ZMod q)) (i j : ι) : ZMod q :=
  match o with
  | none => 0
  | some (p, x) => if (i, j) = p.1 then x else if (j, i) = p.1 then -x else 0

/-- The labeling described by a code of length `L`. -/
def decode (L : ℕ) (t : Fin L → Option (OPair G × ZMod q)) : QLab ι q :=
  fun i j => ∑ k, codeTerm G q (t k) i j

open Classical in
/-- Every perturbation on at most `L` edges agrees on the edges with the labeling of some code. -/
theorem exists_code {L : ℕ} {a : QLab ι q} (ha : Anti q a) (hsupp : (suppQ G q a).card ≤ L) :
    ∃ t : Fin L → Option (OPair G × ZMod q), ∀ i j, G.Adj i j → decode G q L t i j = a i j := by
  -- an oriented representative of each supporting edge
  have hrep : ∀ e : {e // e ∈ suppQ G q a}, ∃ p : OPair G, s(p.1.1, p.1.2) = e.1 ∧
      a p.1.1 p.1.2 ≠ 0 := by
    rintro ⟨e, he⟩
    unfold suppQ at he
    obtain ⟨i, j, hij, hadj, hne⟩ := (Finset.mem_filter.1 he).2
    exact ⟨⟨(i, j), hadj⟩, hij, hne⟩
  choose orient horient using hrep
  -- an injection of the support into Fin L
  have hcard : Fintype.card {e // e ∈ suppQ G q a} ≤ Fintype.card (Fin L) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact hsupp
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let t : Fin L → Option (OPair G × ZMod q) := fun k =>
    if h : ∃ e, emb e = k then
      some (orient (Classical.choose h), a (orient (Classical.choose h)).1.1
        (orient (Classical.choose h)).1.2)
    else none
  have ht_emb : ∀ e, t (emb e) = some (orient e, a (orient e).1.1 (orient e).1.2) := by
    intro e
    have h : ∃ e', emb e' = emb e := ⟨e, rfl⟩
    have hc : Classical.choose h = e := emb.injective (Classical.choose_spec h)
    simp only [t, dif_pos h, hc]
  have ht_none : ∀ k, (¬ ∃ e, emb e = k) → t k = none := by
    intro k hk; simp only [t, dif_neg hk]
  refine ⟨t, fun i j hadj => ?_⟩
  unfold decode
  -- a term at an index coming from an edge e ≠ {i, j} vanishes
  have hterm_other : ∀ e : {e // e ∈ suppQ G q a}, e.1 ≠ s(i, j) →
      codeTerm G q (t (emb e)) i j = 0 := by
    intro e hne
    rw [ht_emb e]
    have h1 : (i, j) ≠ (orient e).1 := by
      intro h; apply hne
      rw [← (horient e).1, ← h]
    have h2 : (j, i) ≠ (orient e).1 := by
      intro h; apply hne
      rw [← (horient e).1, ← h, Sym2.eq_swap]
    simp [codeTerm, h1, h2]
  by_cases hmem : s(i, j) ∈ suppQ G q a
  · set e0 : {e // e ∈ suppQ G q a} := ⟨s(i, j), hmem⟩ with he0
    rw [Finset.sum_eq_single (emb e0)]
    · rw [ht_emb e0]
      have hs := (horient e0).1
      have hpair : ((orient e0).1.1, (orient e0).1.2) = (orient e0).1 := rfl
      rw [show (e0 : Sym2 ι) = s(i, j) from rfl, Sym2.eq_iff] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : (i, j) = (orient e0).1 := by rw [← hpair, h1, h2]
        simp only [codeTerm, this, if_true]
        rw [← this]
      · have hji : (j, i) = (orient e0).1 := by rw [← hpair, h1, h2]
        have hne : (i, j) ≠ (orient e0).1 := by
          rw [← hji]; intro h
          have := (Prod.mk.inj h).1
          exact hadj.ne this
        simp only [codeTerm, hne, if_false, hji, if_true]
        rw [← hji]
        show -a j i = a i j
        rw [ha i j]; simp
    · intro k _ hk
      by_cases hex : ∃ e, emb e = k
      · obtain ⟨e, rfl⟩ := hex
        apply hterm_other e
        intro heq
        apply hk
        have : e = e0 := Subtype.ext heq
        rw [this]
      · rw [ht_none k hex]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hzero : a i j = 0 := by
      by_contra hne
      apply hmem
      unfold suppQ
      exact Finset.mem_filter.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using hadj,
        i, j, rfl, hadj, hne⟩
    rw [hzero]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hex : ∃ e, emb e = k
    · obtain ⟨e, rfl⟩ := hex
      apply hterm_other e
      intro heq
      apply hmem
      rw [← heq]; exact e.2
    · rw [ht_none k hex]; rfl

open Classical in
/-- The codes whose labeling agrees on the edges with some perturbation in `Pert`. -/
def CodeSet (L : ℕ) : Finset (Fin L → Option (OPair G × ZMod q)) :=
  univ.filter (fun t => ∃ a ∈ Pert G q L, ∀ i j, G.Adj i j → decode G q L t i j = a i j)

theorem CodeSet_card (L : ℕ) :
    (CodeSet G q L).card ≤ (1 + Fintype.card (OPair G) * q) ^ L := by
  classical
  refine le_trans (Finset.card_le_univ _) (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  ring

/-- The codes cover the perturbed vectors, in both directions. -/
theorem CodeSet_cover [Nonempty ι] (L : ℕ) (c : QLab ι q) (v : ι → ℂ) :
    (∀ a ∈ Pert G q L, ∃ t ∈ CodeSet G q L,
        uSel G q L c v a = uSel G q L c v (decode G q L t)) ∧
    (∀ t ∈ CodeSet G q L, ∃ a ∈ Pert G q L,
        uSel G q L c v (decode G q L t) = uSel G q L c v a) := by
  classical
  constructor
  · intro a ha
    obtain ⟨_, haA, hasupp⟩ := Finset.mem_filter.1 ha
    obtain ⟨t, ht⟩ := exists_code G q haA hasupp
    refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, ht⟩, ?_⟩
    exact (uSel_edge_congr G q L c v ht).symm
  · intro t ht
    obtain ⟨a, ha, hagree⟩ := (Finset.mem_filter.1 ht).2
    exact ⟨a, ha, uSel_edge_congr G q L c v hagree⟩

open Classical in
/-- **Theorem B with the count.** As `theoremB_prob`, with the union bound over the codes:
`P*(c is not L-good) ≤ pH + (1 + 2m q)^L · 4 exp(-(h0 sin(q β/2))^2 / (2 (1+2q)^2 η2))
+ exp(-2 n t0^2)`, where `2m` is the number of ordered adjacent pairs. -/
theorem theoremB_final [Nonempty ι] (hq : 3 ≤ q) {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (ee : Θ → ℂ) (hee : Measurable ee) (hee0 : ∀ θ, ee θ ≠ 0)
    {L : ℕ} {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_11
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ ρ' eps0 β h0 p t0 pH η2 : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (hρ'1 : 1 ≤ ρ' * lam1) (hρ'2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ' : 0 ≤ ρ')
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0) (ht0 : 0 ≤ t0)
    (hpH : 0 ≤ pH) (hη : 0 < η2)
    (hη2 : 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (p + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20)
    (hp : 0 ≤ p)
    (hSB : (gaussMeasure ι).real {x | ‖H q (alphaOf x) v‖ < h0} ≤ pH)
    (hARC : ∀ u : ℂ, ν.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (ee θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ p) :
    probB ν {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => ee (ω.2 i))) c}
      ≤ ENNReal.ofReal (pH + ((1 + Fintype.card (OPair G) * q) ^ L : ℕ) *
          (4 * Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))))
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) := by
  obtain ⟨hcov, hcov'⟩ := CodeSet_cover G q L c v
  have h := theoremB_prob G q hq ν ee hee hee0 hc hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ
    hρ'1 hρ'2 hρ' heps hβ0 hβ hh0 ht0 hpH hη hη2 hcond hp hSB hARC (CodeSet G q L)
    (fun t => uSel G q L c v (decode G q L t)) hcov hcov'
  refine le_trans h (ENNReal.ofReal_le_ofReal ?_)
  have hX : 0 ≤ 4 * Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2
      / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))) := by positivity
  have hcard : ((CodeSet G q L).card : ℝ) ≤ ((1 + Fintype.card (OPair G) * q) ^ L : ℕ) := by
    exact_mod_cast CodeSet_card G q L
  have := mul_le_mul_of_nonneg_right hcard hX
  linarith

/-! ### H1: the small-ball bound, and Theorem B with `hSB` discharged -/

open SP360H in
/-- **H1.** For `α` with independent `N(0, 1/2)` real and imaginary parts and a fixed `y` with
`∑ |y_i|^2 = 1`: `P(|∑ α_i y_i| < h) ≤ 4 h^2 / π`. -/
theorem small_ball_lin (y : ι → ℂ) (hy : ∑ i, ‖y i‖ ^ 2 = 1) {h : ℝ} (hh : 0 ≤ h) :
    (gaussMeasure ι).real {ω | ‖∑ i, alphaOf ω i * y i‖ < h} ≤ 4 * h ^ 2 / Real.pi := by
  classical
  have hμ : gaussMeasure ι = gpi (ι ⊕ ι) (1 / 2) := rfl
  rw [hμ]
  set μ := gpi (ι ⊕ ι) (1 / 2) with hμdef
  let cRe : ι ⊕ ι → ℝ := Sum.elim (fun i => (y i).re) (fun i => -(y i).im)
  let cIm : ι ⊕ ι → ℝ := Sum.elim (fun i => (y i).im) (fun i => (y i).re)
  have hRe : ∀ ω : ι ⊕ ι → ℝ, (∑ i, alphaOf ω i * y i).re = ∑ k, cRe k * ω k := by
    intro ω
    rw [Complex.re_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [alphaOf, cRe, Complex.mul_re]; ring
  have hIm : ∀ ω : ι ⊕ ι → ℝ, (∑ i, alphaOf ω i * y i).im = ∑ k, cIm k * ω k := by
    intro ω
    rw [Complex.im_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [alphaOf, cIm, Complex.mul_im]; ring
  have hnRe : ∑ k, cRe k ^ 2 = 1 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← hy]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [cRe, Sum.elim_inl, Sum.elim_inr]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnIm : ∑ k, cIm k ^ 2 = 1 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← hy]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [cIm, Sum.elim_inl, Sum.elim_inr]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have horth : ∑ k, cRe k * cIm k = 0 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp only [cRe, cIm, Sum.elim_inl, Sum.elim_inr]; ring
  set X : (ι ⊕ ι → ℝ) → ℝ := fun ω => ∑ k, cRe k * ω k with hX
  set Y : (ι ⊕ ι → ℝ) → ℝ := fun ω => ∑ k, cIm k * ω k with hY
  have hXm : Measurable X :=
    Finset.measurable_sum _ (fun k _ => (measurable_const (a := cRe k)).mul (measurable_pi_apply k))
  have hYm : Measurable Y :=
    Finset.measurable_sum _ (fun k _ => (measurable_const (a := cIm k)).mul (measurable_pi_apply k))
  have hind : IndepFun X Y μ := indep_lin (1 / 2) cRe cIm horth
  have hsub : {ω : ι ⊕ ι → ℝ | ‖∑ i, alphaOf ω i * y i‖ < h}
      ⊆ X ⁻¹' Set.Ioo (-h) h ∩ Y ⁻¹' Set.Ioo (-h) h := by
    intro ω hω
    have hω' : ‖∑ i, alphaOf ω i * y i‖ < h := hω
    set Z := ∑ i, alphaOf ω i * y i with hZ
    have h1 : |Z.re| ≤ ‖Z‖ := Complex.abs_re_le_norm Z
    have h2 : |Z.im| ≤ ‖Z‖ := Complex.abs_im_le_norm Z
    have hre : |X ω| < h := by rw [hX]; simp only; rw [← hRe ω]; linarith
    have him : |Y ω| < h := by rw [hY]; simp only; rw [← hIm ω]; linarith
    exact ⟨⟨by linarith [(abs_lt.1 hre).1], (abs_lt.1 hre).2⟩,
      ⟨by linarith [(abs_lt.1 him).1], (abs_lt.1 him).2⟩⟩
  have hprod : μ (X ⁻¹' Set.Ioo (-h) h ∩ Y ⁻¹' Set.Ioo (-h) h)
      = μ (X ⁻¹' Set.Ioo (-h) h) * μ (Y ⁻¹' Set.Ioo (-h) h) :=
    hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo measurableSet_Ioo
  have hhalf : ((1 / 2 : ℝ≥0)) ≠ 0 := by norm_num
  have hone : ∀ (W : (ι ⊕ ι → ℝ) → ℝ), Measurable W → μ.map W = gaussianReal 0 (1 / 2) →
      μ.real (W ⁻¹' Set.Ioo (-h) h) ≤ 2 * h / Real.sqrt Real.pi := by
    intro W hW hlaw
    have h1 : μ (W ⁻¹' Set.Ioo (-h) h) = gaussianReal 0 (1 / 2) (Set.Ioo (-h) h) := by
      rw [← hlaw, Measure.map_apply hW measurableSet_Ioo]
    have h2 := gauss_interval (1 / 2) hhalf hh
    rw [measureReal_def, h1, ← measureReal_def]
    refine le_trans h2 (le_of_eq ?_)
    congr 2
    push_cast; ring
  have hX1 := hone X hXm (law_lin (1 / 2) cRe hnRe)
  have hY1 := hone Y hYm (law_lin (1 / 2) cIm hnIm)
  have hreal : μ.real (X ⁻¹' Set.Ioo (-h) h ∩ Y ⁻¹' Set.Ioo (-h) h)
      = μ.real (X ⁻¹' Set.Ioo (-h) h) * μ.real (Y ⁻¹' Set.Ioo (-h) h) := by
    rw [measureReal_def, hprod, ENNReal.toReal_mul]; rfl
  have hsqrt : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  calc μ.real {ω | ‖∑ i, alphaOf ω i * y i‖ < h}
      ≤ μ.real (X ⁻¹' Set.Ioo (-h) h ∩ Y ⁻¹' Set.Ioo (-h) h) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = μ.real (X ⁻¹' Set.Ioo (-h) h) * μ.real (Y ⁻¹' Set.Ioo (-h) h) := hreal
    _ ≤ (2 * h / Real.sqrt Real.pi) * (2 * h / Real.sqrt Real.pi) :=
        mul_le_mul hX1 hY1 measureReal_nonneg (by positivity)
    _ = 4 * h ^ 2 / Real.pi := by
        rw [div_mul_div_comm, Real.mul_self_sqrt Real.pi_pos.le]; ring

/-- **H1 for `H(v)`.** If `|v| = 1` then `P(|H(α, v)| < h0) ≤ 4 h0^2 / π`. -/
theorem small_ball_H (v : ι → ℂ) (hv1 : nsq v = 1) {h0 : ℝ} (hh0 : 0 ≤ h0) :
    (gaussMeasure ι).real {x | ‖H q (alphaOf x) v‖ < h0} ≤ 4 * h0 ^ 2 / Real.pi := by
  have hy : ∑ i, ‖Jq q (v i)‖ ^ 2 = 1 := by
    rw [← hv1]; unfold nsq
    exact Finset.sum_congr rfl (fun i _ => by rw [norm_Jq])
  exact small_ball_lin (fun i => Jq q (v i)) hy hh0

open Classical in
/-- **Theorem B with the small-ball bound proved** (`pH = 4 h0^2 / π`). The only remaining
unproved input is `hARC`, the arc bound for the law `ν` of one offset; it holds with
`p = q β / π` for offsets uniform on the circle (by hand) and fails for laws concentrated on the
`q`-th roots of unity. -/
theorem theoremB_smallball [Nonempty ι] (hq : 3 ≤ q) {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (ee : Θ → ℂ) (hee : Measurable ee) (hee0 : ∀ θ, ee θ ≠ 0)
    {L : ℕ} {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ ρ' eps0 β h0 p t0 η2 : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (hρ'1 : 1 ≤ ρ' * lam1) (hρ'2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ' : 0 ≤ ρ')
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0) (ht0 : 0 ≤ t0)
    (hη : 0 < η2)
    (hη2 : 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (p + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20)
    (hp : 0 ≤ p)
    (hARC : ∀ u : ℂ, ν.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (ee θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ p) :
    probB ν {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => ee (ω.2 i))) c}
      ≤ ENNReal.ofReal (4 * h0 ^ 2 / Real.pi + ((1 + Fintype.card (OPair G) * q) ^ L : ℕ) *
          (4 * Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))))
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) :=
  theoremB_final G q hq ν ee hee hee0 hc hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ hρ'1 hρ'2 hρ'
    heps hβ0 hβ hh0 ht0 (by positivity) hη hη2 hcond hp (small_ball_H q v hv1 hh0.le) hARC

end Final

/-! ### B1: the arc bound for offsets uniform on the circle -/

section Arc

/-- The offset `exp(i θ)`. -/
def eOf (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem wm__gh_jkivilin_536f7510_11 : True := trivial

theorem eOf_ne_zero (θ : ℝ) : eOf θ ≠ 0 := Complex.exp_ne_zero _

theorem measurable_eOf : Measurable eOf := by
  unfold eOf
  exact Complex.measurable_exp.comp (Complex.measurable_ofReal.mul_const _)

/-- **Key step.** If `θ + arg u` is at distance at least `β` from every boundary angle
`(2j+1)π/q`, then `e u` is at least `β` inside some sector. -/
theorem good_angle {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q)
    {u : ℂ} (hu : u ≠ 0) (θ : ℝ)
    (hfar : ∀ j : ℤ, β ≤ |θ + Complex.arg u - (2 * (j : ℝ) + 1) * Real.pi / q|) :
    ∃ k : ℕ, |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hpi := Real.pi_pos
  set φ : ℝ := Complex.arg u with hφ
  set t : ℝ := θ + φ with ht
  set k0 : ℤ := round (t * q / (2 * Real.pi)) with hk0
  set d : ℝ := t - 2 * Real.pi * k0 / q with hd
  -- |d| ≤ π/q
  have hround := abs_sub_round (t * q / (2 * Real.pi))
  have hd1 : |d| ≤ Real.pi / q := by
    have hfac : d = (t * q / (2 * Real.pi) - k0) * (2 * Real.pi / q) := by
      rw [hd]; field_simp
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / q)]
    calc |t * q / (2 * Real.pi) - k0| * (2 * Real.pi / q)
        ≤ (1 / 2) * (2 * Real.pi / q) := mul_le_mul_of_nonneg_right hround (by positivity)
      _ = Real.pi / q := by ring
  -- |d| ≤ π/q - β
  have hd2 : |d| ≤ Real.pi / q - β := by
    rw [abs_le] at hd1 ⊢
    constructor
    · by_contra hlt
      have hlt' : d < -(Real.pi / q - β) := not_le.1 hlt
      have h := hfar (k0 - 1)
      have heq : t - (2 * ((k0 - 1 : ℤ) : ℝ) + 1) * Real.pi / q = d + Real.pi / q := by
        rw [hd]; push_cast; field_simp; ring
      rw [heq, abs_of_nonneg (by linarith [hd1.1])] at h
      linarith
    · by_contra hgt
      have hgt' : Real.pi / q - β < d := not_le.1 hgt
      have h := hfar k0
      have heq : t - (2 * (k0 : ℝ) + 1) * Real.pi / q = d - Real.pi / q := by
        rw [hd]; field_simp; ring
      rw [heq, abs_of_nonpos (by linarith [hd1.2])] at h
      linarith
  -- the residue of k0 mod q as a natural number
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set r : ℤ := k0 % q with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hqz
  set k : ℕ := r.toNat with hk
  have hkr : (k : ℤ) = r := Int.toNat_of_nonneg hr0
  set m : ℤ := k0 / q with hm
  have hk0eq : k0 = q * m + k := by
    rw [hkr, hr, hm]; exact (Int.mul_ediv_add_emod k0 q).symm
  refine ⟨k, ?_⟩
  -- compute the product
  have hu' := Complex.norm_mul_exp_arg_mul_I u
  have hzk : (zeta q)⁻¹ ^ k = Complex.exp (-(k : ℂ) * (2 * Real.pi * Complex.I / q)) := by
    unfold zeta
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; ring
  have hprod : eOf θ * u * (zeta q)⁻¹ ^ k
      = ((‖u‖ : ℝ) : ℂ) * Complex.exp ((d : ℂ) * Complex.I) := by
    have hk0c : (k0 : ℂ) = (q : ℂ) * (m : ℂ) + (k : ℂ) := by exact_mod_cast hk0eq
    have hexp : Complex.exp ((d : ℂ) * Complex.I)
        = Complex.exp ((θ : ℂ) * Complex.I + (φ : ℂ) * Complex.I
            + -(k : ℂ) * (2 * Real.pi * Complex.I / q)) := by
      have : (θ : ℂ) * Complex.I + (φ : ℂ) * Complex.I + -(k : ℂ) * (2 * Real.pi * Complex.I / q)
          = (d : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hd, ht]; push_cast; rw [hk0c]; field_simp; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, Complex.exp_add, Complex.exp_add, hzk]
    conv_lhs => rw [← hu']
    unfold eOf
    ring
  rw [hprod, Complex.arg_real_mul _ (norm_pos_iff.2 hu), Complex.arg_exp_mul_I]
  have hpiq : Real.pi / q ≤ Real.pi := div_le_self hpi.le (by exact_mod_cast hq)
  have hmem : d ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    have := abs_le.1 hd2
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_12
    constructor <;> linarith [this.1, this.2]
  rw [(toIocMod_eq_self Real.two_pi_pos).2 hmem]
  exact hd2

/-- The uniform law on `(-π, π]`. -/
def unifAngle : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • (volume.restrict (Set.Ioc (-Real.pi) Real.pi))

private theorem wm__gh_jkivilin_536f7510_12 : True := trivial

instance : IsProbabilityMeasure unifAngle := by
  constructor
  unfold unifAngle
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  have : 1 / (2 * Real.pi) * (Real.pi - -Real.pi) = 1 := by
    field_simp; ring
  rw [this, ENNReal.ofReal_one]

/-- **B1, the arc bound.** For `θ` uniform on `(-π, π]` and any fixed `u`:
`P(e u is not at least β inside a sector) ≤ (q + 1) β / π`. -/
theorem arc_bound {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (u : ℂ) :
    unifAngle.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ (q + 1) * β / Real.pi := by
  classical
  have hpi := Real.pi_pos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hrhs : 0 ≤ (q + 1) * β / Real.pi := by positivity
  by_cases hu : u = 0
  · have hempty : {θ : ℝ | ¬ ∃ k : ℕ,
        |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} = ∅ := by
      ext θ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      refine ⟨0, ?_⟩
      rw [hu]; simp; linarith
    rw [hempty]; simpa using hrhs
  set φ : ℝ := Complex.arg u with hφ
  let c : ℤ → ℝ := fun j => (2 * (j : ℝ) + 1) * Real.pi / q - φ
  set a : ℝ := (q : ℝ) / (2 * Real.pi) * (-Real.pi - β + φ) - 1 / 2 with ha
  let J : Finset ℤ := Finset.Ioc ⌊a⌋ (⌊a⌋ + q + 1)
  have hJcard : J.card = q + 1 := by
    simp only [J, Int.card_Ioc]
    have : ⌊a⌋ + (q : ℤ) + 1 - ⌊a⌋ = ((q + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  -- the bad set inside (-π, π] is covered by the arcs with index in J
  have hsub : {θ : ℝ | ¬ ∃ k : ℕ,
      |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ∩ Set.Ioc (-Real.pi) Real.pi
      ⊆ ⋃ j ∈ J, Set.Ioo (c j - β) (c j + β) := by
    rintro θ ⟨hbad, hθ⟩
    have hex : ∃ j : ℤ, |θ + φ - (2 * (j : ℝ) + 1) * Real.pi / q| < β := by
      by_contra hno
      push_neg at hno
      exact hbad (good_angle hq hβ0 hβ hu θ hno)
    obtain ⟨j, hj⟩ := hex
    have hj' := abs_lt.1 hj
    have hθI : θ ∈ Set.Ioo (c j - β) (c j + β) := by
      simp only [c, Set.mem_Ioo]; constructor <;> linarith [hj'.1, hj'.2]
    refine Set.mem_iUnion₂.2 ⟨j, ?_, hθI⟩
    -- j ∈ J
    have hc1 : -Real.pi - β < c j := by linarith [hθI.2, hθ.1]
    have hc2 : c j < Real.pi + β := by linarith [hθI.1, hθ.2]
    have hja : a < j := by
      rw [ha]
      have h1 : -Real.pi - β + φ < (2 * (j : ℝ) + 1) * Real.pi / q := by
        simp only [c] at hc1; linarith
      have h2 : (q : ℝ) / (2 * Real.pi) * (-Real.pi - β + φ)
          < (q : ℝ) / (2 * Real.pi) * ((2 * (j : ℝ) + 1) * Real.pi / q) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      have h3 : (q : ℝ) / (2 * Real.pi) * ((2 * (j : ℝ) + 1) * Real.pi / q) = j + 1 / 2 := by
        field_simp
      linarith
    have hjb : (j : ℝ) < a + q + 1 := by
      rw [ha]
      have h1 : (2 * (j : ℝ) + 1) * Real.pi / q < Real.pi + β + φ := by
        simp only [c] at hc2; linarith
      have h2 : (q : ℝ) / (2 * Real.pi) * ((2 * (j : ℝ) + 1) * Real.pi / q)
          < (q : ℝ) / (2 * Real.pi) * (Real.pi + β + φ) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
      have h3 : (q : ℝ) / (2 * Real.pi) * ((2 * (j : ℝ) + 1) * Real.pi / q) = j + 1 / 2 := by
        field_simp
      have h4 : (q : ℝ) / (2 * Real.pi) * (Real.pi + β + φ)
          = (q : ℝ) / (2 * Real.pi) * (-Real.pi - β + φ) + q + q * β / Real.pi := by
        field_simp; ring
      have h5 : (q : ℝ) * β / Real.pi ≤ 1 := by
        rw [div_le_one hpi]
        have := mul_le_mul_of_nonneg_left hβ hqpos.le
        rwa [mul_div_cancel₀ _ hqpos.ne'] at this
      linarith
    simp only [J, Finset.mem_Ioc]
    constructor
    · exact Int.floor_lt.2 hja
    · have hfl : a < ⌊a⌋ + 1 := Int.lt_floor_add_one a
      have : (j : ℝ) < ((⌊a⌋ + q + 1 + 1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      omega
  -- measure
  have hmeas : unifAngle {θ | ¬ ∃ k : ℕ,
      |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β}
      ≤ ENNReal.ofReal ((q + 1) * β / Real.pi) := by
    unfold unifAngle
    rw [Measure.smul_apply, Measure.restrict_apply' measurableSet_Ioc, smul_eq_mul]
    have h1 : volume ({θ : ℝ | ¬ ∃ k : ℕ,
        |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β}
        ∩ Set.Ioc (-Real.pi) Real.pi) ≤ ∑ j ∈ J, volume (Set.Ioo (c j - β) (c j + β)) :=
      le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _)
    have h2 : ∑ j ∈ J, volume (Set.Ioo (c j - β) (c j + β))
        = ENNReal.ofReal ((q + 1) * (2 * β)) := by
      have : ∀ j ∈ J, volume (Set.Ioo (c j - β) (c j + β)) = ENNReal.ofReal (2 * β) := by
        intro j _
        rw [Real.volume_Ioo]; congr 1; ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, hJcard, nsmul_eq_mul,
        show ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) by push_cast; ring,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc ENNReal.ofReal (1 / (2 * Real.pi)) * volume ({θ : ℝ | ¬ ∃ k : ℕ,
          |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β}
          ∩ Set.Ioc (-Real.pi) Real.pi)
        ≤ ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal ((q + 1) * (2 * β)) := by
          rw [← h2]; gcongr
      _ = ENNReal.ofReal ((q + 1) * β / Real.pi) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  exact ENNReal.toReal_le_of_le_ofReal hrhs hmeas


end Arc

/-! ### Theorem B with all probabilistic steps proved -/

section FinalUniform

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q]

open Classical in
/-- **Theorem B, fully formal on its stated hypotheses.** Offsets `e_i = exp(i θ_i)` with `θ_i`
independent and uniform on `(-π, π]`, `α` with independent `N(0, 1/2)` real and imaginary parts.
For a labeling `c` with the spectral hypotheses and condition (D) with boundary fraction
`(q+1) β / π + t0`:
`P*(c is not L-good) ≤ 4 h0^2 / π
  + (1 + 2m q)^L · 4 exp(-(h0 sin(q β/2))^2 / (2 (1+2q)^2 η2)) + exp(-2 n t0^2)`.
No probabilistic hypothesis remains. -/
theorem theoremB_uniform [Nonempty ι] (hq : 3 ≤ q)
    {L : ℕ} {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ ρ' eps0 β h0 t0 η2 : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (hρ'1 : 1 ≤ ρ' * lam1) (hρ'2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ' : 0 ≤ ρ')
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0) (ht0 : 0 ≤ t0)
    (hη : 0 < η2)
    (hη2 : 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + ((q + 1) * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20) :
    probB unifAngle {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c}
      ≤ ENNReal.ofReal (4 * h0 ^ 2 / Real.pi + ((1 + Fintype.card (OPair G) * q) ^ L : ℕ) *
          (4 * Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))))
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) :=
  theoremB_smallball G q hq unifAngle eOf measurable_eOf eOf_ne_zero hc hv1 hv hlam hdeg htop
    hflat hρ1 hρ2 hρ hρ'1 hρ'2 hρ' heps hβ0 hβ hh0 ht0 hη hη2 hcond (by positivity)
    (fun u => arc_bound (by omega) hβ0 hβ u)

end FinalUniform

end SP360C

end

#print axioms SP360C.lemma0
#print axioms SP360C.lemma0_count
#print axioms SP360C.arg_close
#print axioms SP360C.theoremB_core
#print axioms SP360C.phase_step
#print axioms SP360C.theoremB_graph
#print axioms SP360C.theoremB_cond
#print axioms SP360C.exists_maximiser
#print axioms SP360C.isMaximiser_gauge
#print axioms SP360C.sector_unique
#print axioms SP360C.phaseDecoder_isPhaseDecoder
#print axioms SP360C.phaseDecoder_equivariant
#print axioms SP360C.theoremB_phaseDecoder
#print axioms SP360C.Jq_lipschitz
#print axioms SP360C.dist_whole
#print axioms SP360C.EU_union
#print axioms SP360C.aligned_close
#print axioms SP360C.good_of_events
#print axioms SP360C.prob_bound
#print axioms SP360C.theoremB_prob
#print axioms SP360C.CodeSet_cover
#print axioms SP360C.CodeSet_card
#print axioms SP360C.theoremB_final
#print axioms SP360C.small_ball_H
#print axioms SP360C.theoremB_smallball
#print axioms SP360C.arc_bound
#print axioms SP360C.theoremB_uniform

-- ===== END OF VERBATIM COPY OF 360 DecoderQ.lean =====

/-! # Project 361: new material (below the verbatim copy)

T1: Corollary B1 (averaging). T2: edge labelings `(Z/q)^E`, Xiao's (4.1) and (4.2) on them.
T3: Corollary B1 in counting form, the premise of Xiao's Lemma 4.2. T5: sharper constants. -/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal

noncomputable section

namespace SP361

open SP360C SP360P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## T1. Corollary B1: the averaging step -/

open Classical in
/-- **First moment, for outer measures.** On a probability space, if each of finitely many sets
`Bad c`, `c ∈ Ω`, has (outer) measure at most `δ`, then some point lies in at most `δ · #Ω` of them.
The sets need not be measurable: each is replaced by its measurable hull `toMeasurable`, which has
the same measure. -/
theorem exists_point_few_bad {Ω' : Type*} [MeasurableSpace Ω'] (μ : Measure Ω')
    [IsProbabilityMeasure μ] {X : Type*} (Ω : Finset X) (Bad : X → Set Ω') {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ c ∈ Ω, μ (Bad c) ≤ ENNReal.ofReal δ) :
    ∃ ω : Ω', ((Ω.filter (fun c => ω ∈ Bad c)).card : ℝ) ≤ δ * Ω.card := by
  classical
  set M : X → Set Ω' := fun c => toMeasurable μ (Bad c) with hM
  have hMm : ∀ c, MeasurableSet (M c) := fun c => measurableSet_toMeasurable μ _
  let f : Ω' → ℝ≥0∞ := fun ω => ∑ c ∈ Ω, (M c).indicator 1 ω
  have hfm : Measurable f :=
    Finset.measurable_sum _ (fun c _ => measurable_one.indicator (hMm c))
  have hint : ∫⁻ ω, f ω ∂μ ≤ Ω.card * ENNReal.ofReal δ := by
    simp only [f]
    rw [lintegral_finsetSum _ (fun c _ => measurable_one.indicator (hMm c))]
    calc ∑ c ∈ Ω, ∫⁻ ω, (M c).indicator 1 ω ∂μ = ∑ c ∈ Ω, μ (Bad c) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [lintegral_indicator_one (hMm c), measure_toMeasurable]
      _ ≤ ∑ _c ∈ Ω, ENNReal.ofReal δ := Finset.sum_le_sum hbad
      _ = Ω.card * ENNReal.ofReal δ := by rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨ω, hω⟩ := exists_le_lintegral (μ := μ) hfm.aemeasurable
  refine ⟨ω, ?_⟩
  have hcount : f ω = ((Ω.filter (fun c => ω ∈ M c)).card : ℝ≥0∞) := by
    simp only [f]
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases h : ω ∈ M c <;> simp [h]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_13
  have hsub : (Ω.filter (fun c => ω ∈ Bad c)).card ≤ (Ω.filter (fun c => ω ∈ M c)).card := by
    apply Finset.card_le_card
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, subset_toMeasurable μ _ hc.2⟩
  have h1 : ENNReal.ofReal ((Ω.filter (fun c => ω ∈ M c)).card : ℝ)
      ≤ ENNReal.ofReal ((Ω.card : ℝ) * δ) := by
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ← hcount]
    exact hω.trans hint
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 : ((Ω.filter (fun c => ω ∈ Bad c)).card : ℝ) ≤ (Ω.filter (fun c => ω ∈ M c)).card := by
    exact_mod_cast hsub
  linarith [mul_comm δ (Ω.card : ℝ)]

private theorem wm__gh_jkivilin_536f7510_13 : True := trivial

instance probB_isProb {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (probB (ι := ι) ν) := by
  unfold probB; infer_instance

section CorB1

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q]

/-- The right side of the bound of `theoremB_uniform`. -/
def boundB (L : ℕ) (β h0 t0 η2 : ℝ) : ℝ :=
  4 * h0 ^ 2 / Real.pi + ((1 + Fintype.card (OPair G) * q) ^ L : ℕ) *
    (4 * Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))))
  + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)

theorem boundB_nonneg (L : ℕ) (β h0 t0 η2 : ℝ) : 0 ≤ boundB G q L β h0 t0 η2 := by
  unfold boundB; positivity

open Classical in
/-- The hypotheses of `theoremB_uniform` for one labeling `c`, for some choice of all its
parameters, with the right side of its bound at most `δ`. Only `L` is fixed: it is the one
parameter the decoder depends on. -/
def HypB (L : ℕ) (δ : ℝ) (c : QLab ι q) : Prop :=
  Anti q c ∧ ∃ (v : ι → ℂ) (lam1 lam2 Delta mu ρ ρ' eps0 β h0 t0 η2 : ℝ),
    nsq v = 1 ∧ (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v ∧ 0 < lam1 ∧
    (∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta) ∧
    (∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2)) ∧
    (∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu) ∧
    1 ≤ ρ * lam1 ∧ 2 ≤ ρ * (lam1 - lam2) ∧ 0 ≤ ρ ∧
    1 ≤ ρ' * lam1 ∧ 1 ≤ ρ' * (lam1 - lam2) ∧ 0 ≤ ρ' ∧
    0 < eps0 ∧ 0 < β ∧ β ≤ Real.pi / q ∧ 0 < h0 ∧ 0 ≤ t0 ∧ 0 < η2 ∧
    2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2 ∧
    ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + ((q + 1) * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20 ∧
    boundB G q L β h0 t0 η2 ≤ δ

theorem HypB.delta_nonneg {L : ℕ} {δ : ℝ} {c : QLab ι q} (hc : HypB G q L δ c) : 0 ≤ δ := by
  obtain ⟨hA, v, lam1, lam2, Delta, mu, ρ, ρ', eps0, β, h0, t0, η2, hv1, hv, hlam, hdeg, htop,
    hflat, hρ1, hρ2, hρ, hρ'1, hρ'2, hρ', heps, hβ0, hβ, hh0, ht0, hη, hη2, hcond, hδ⟩ := hc
  exact le_trans (boundB_nonneg G q L β h0 t0 η2) hδ

/-- Theorem B for one labeling, in the form used by the averaging step. -/
theorem prob_bad_le [Nonempty ι] (hq : 3 ≤ q) {L : ℕ} {δ : ℝ} {c : QLab ι q}
    (hc : HypB G q L δ c) :
    probB unifAngle {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c} ≤ ENNReal.ofReal δ := by
  obtain ⟨hA, v, lam1, lam2, Delta, mu, ρ, ρ', eps0, β, h0, t0, η2, hv1, hv, hlam, hdeg, htop,
    hflat, hρ1, hρ2, hρ, hρ'1, hρ'2, hρ', heps, hβ0, hβ, hh0, ht0, hη, hη2, hcond, hδ⟩ := hc
  exact le_trans (theoremB_uniform G q hq hA hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ hρ'1 hρ'2
    hρ' heps hβ0 hβ hh0 ht0 hη hη2 hcond) (ENNReal.ofReal_le_ofReal hδ)

open Classical in
/-- **Corollary B1 (T1).** Let `Ω` be a finite set of labelings, each satisfying the hypotheses of
Theorem B (`theoremB_uniform`) with the right side of its bound at most `δ`. Then one point
`(α, θ)` of the probability space makes all but at most `δ · #Ω` labelings of `Ω` `L`-good for the
decoder `phaseDecoder G q L α (exp(i θ))`. -/
theorem corollaryB1 [Nonempty ι] (hq : 3 ≤ q) (L : ℕ) (Ω : Finset (QLab ι q)) {δ : ℝ}
    (hΩ : ∀ c ∈ Ω, HypB G q L δ c) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      ((Ω.filter (fun c => ¬ LGoodQ G q L
          (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c)).card : ℝ)
        ≤ δ * Ω.card := by
  rcases Ω.eq_empty_or_nonempty with hE | ⟨c0, hc0⟩
  · exact ⟨(0, 0), by simp [hE]⟩
  have hδ : 0 ≤ δ := (hΩ c0 hc0).delta_nonneg G q
  obtain ⟨ω, hω⟩ := exists_point_few_bad (probB unifAngle) Ω
    (fun c => {ω | ¬ LGoodQ G q L (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c})
    hδ (fun c hc => prob_bad_le G q hq (hΩ c hc))
  exact ⟨ω, by simpa only [Set.mem_setOf_eq] using hω⟩

open Classical in
/-- **Corollary B1 with common parameters**, as in the by-hand statement: the parameters that
enter the bound (`β, h0, t0, η2`) are common, the spectral data may depend on the labeling, and
`δ_F` is the right side of `theoremB_uniform`. -/
theorem corollaryB1_common [Nonempty ι] (hq : 3 ≤ q) (L : ℕ) (Ω : Finset (QLab ι q))
    (hA : ∀ c ∈ Ω, Anti q c) (v : QLab ι q → ι → ℂ) (lam1 lam2 Delta mu ρ ρ' eps0 : QLab ι q → ℝ)
    {β h0 t0 η2 : ℝ}
    (hv1 : ∀ c ∈ Ω, nsq (v c) = 1)
    (hv : ∀ c ∈ Ω, (phaseAdj G q c).mulVec (v c) = (lam1 c : ℂ) • v c)
    (hlam : ∀ c ∈ Ω, 0 < lam1 c)
    (hdeg : ∀ c ∈ Ω, ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta c)
    (htop : ∀ c ∈ Ω, ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 c * ‖star (v c) ⬝ᵥ x‖ ^ 2 + lam2 c * (nsq x - ‖star (v c) ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ c ∈ Ω, ∀ K : Finset ι, K.card ≤ 4 * L → mass K (v c) ≤ mu c)
    (hρ1 : ∀ c ∈ Ω, 1 ≤ ρ c * lam1 c) (hρ2 : ∀ c ∈ Ω, 2 ≤ ρ c * (lam1 c - lam2 c))
    (hρ : ∀ c ∈ Ω, 0 ≤ ρ c) (hρ'1 : ∀ c ∈ Ω, 1 ≤ ρ' c * lam1 c)
    (hρ'2 : ∀ c ∈ Ω, 1 ≤ ρ' c * (lam1 c - lam2 c)) (hρ' : ∀ c ∈ Ω, 0 ≤ ρ' c)
    (heps : ∀ c ∈ Ω, 0 < eps0 c) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0)
    (ht0 : 0 ≤ t0) (hη : 0 < η2)
    (hη2 : ∀ c ∈ Ω, 2 * (ρ' c * ((2 * lam1 c + Delta c) * mu c))
        + 2 * Real.sqrt (mu c * (((2 * lam1 c + Delta c) * mu c) / lam1 c)) ≤ η2)
    (hcond : ∀ c ∈ Ω,
      ((univ.filter (fun i => ‖v c i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 c ^ 2)).card : ℝ)
        + ((q + 1) * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ c * ((2 * lam1 c + Delta c) * mu c))
            / (eps0 c ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      ((Ω.filter (fun c => ¬ LGoodQ G q L
          (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c)).card : ℝ)
        ≤ (4 * h0 ^ 2 / Real.pi + ((1 + Fintype.card (OPair G) * q) ^ L : ℕ) *
          (4 * Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / (2 * ((1 + 2 * (q : ℝ)) ^ 2 * η2))))
          + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) * Ω.card :=
  corollaryB1 G q hq L Ω (fun c hc => ⟨hA c hc, v c, lam1 c, lam2 c, Delta c, mu c, ρ c, ρ' c,
    eps0 c, β, h0, t0, η2, hv1 c hc, hv c hc, hlam c hc, hdeg c hc, htop c hc, hflat c hc,
    hρ1 c hc, hρ2 c hc, hρ c hc, hρ'1 c hc, hρ'2 c hc, hρ' c hc, heps c hc, hβ0, hβ, hh0, ht0, hη,
    hη2 c hc, hcond c hc, le_rfl⟩)

end CorB1

/-! ## T2. Edge labelings `(Z/q)^E` -/

/-- An orientation of the pairs of `ι`: for distinct `i, j` exactly one of `r i j`, `r j i` holds.
The edge `{i, j}` of `G` is oriented from `i` (tail) to `j` (head) when `r i j`. Every orientation
of the edges of `G` extends to such a relation. -/
structure Orient (ι : Type) where
  r : ι → ι → Prop
  dec : DecidableRel r
  tourn : ∀ i j, i ≠ j → (r i j ↔ ¬ r j i)

attribute [instance] Orient.dec

/-- The orientation given by an enumeration of `ι`. -/
def stdOrient (ι : Type) [Fintype ι] [DecidableEq ι] : Orient ι where
  r i j := Fintype.equivFin ι i < Fintype.equivFin ι j
  dec := fun _ _ => inferInstance
  tourn := by
    intro i j hij
    have h : Fintype.equivFin ι i ≠ Fintype.equivFin ι j :=
      fun h => hij ((Fintype.equivFin ι).injective h)
    constructor
    · intro h1 h2; exact lt_asymm h1 h2
    · intro h1
      rcases lt_or_gt_of_ne h with h2 | h2
      · exact h2
      · exact absurd h2 h1

section Edge

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q] (o : Orient ι)

/-- Edge labelings, `(Z/q)^E`. -/
abbrev ELab := G.edgeSet → ZMod q

/-- The edge `{i, j}` as an element of `G.edgeSet`. -/
def edgeOf {i j : ι} (h : G.Adj i j) : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.2 h⟩

theorem edgeOf_swap {i j : ι} (h : G.Adj i j) : edgeOf G h.symm = edgeOf G h :=
  Subtype.ext Sym2.eq_swap

/-- The labeling on ordered pairs of an edge labeling: `x_e` along the orientation of `e`,
`-x_e` against it, `0` off the edges. -/
def toQ (x : ELab G q) : QLab ι q := fun i j =>
  if h : G.Adj i j then (if o.r i j then x (edgeOf G h) else -x (edgeOf G h)) else 0

theorem toQ_adj (x : ELab G q) {i j : ι} (h : G.Adj i j) :
    toQ G q o x i j = if o.r i j then x (edgeOf G h) else -x (edgeOf G h) := dif_pos h

theorem toQ_off (x : ELab G q) {i j : ι} (h : ¬ G.Adj i j) : toQ G q o x i j = 0 := dif_neg h

/-- The value of an ordered-pair labeling on an unordered pair, read along the orientation. -/
def orientVal (c : QLab ι q) : Sym2 ι → ZMod q :=
  Sym2.lift ⟨fun i j => if o.r i j then c i j else c j i, by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases h : o.r i j
      · have h' : ¬ o.r j i := (o.tourn i j hij).1 h
        simp [h, h']
      · have h' : o.r j i := by
          by_contra h'; exact h ((o.tourn i j hij).2 h')
        simp [h, h']⟩

theorem orientVal_mk (c : QLab ι q) (i j : ι) :
    orientVal q o c s(i, j) = if o.r i j then c i j else c j i := rfl

/-- The edge labeling of a labeling on ordered pairs: its value along each oriented edge. -/
def ofQ (c : QLab ι q) : ELab G q := fun e => orientVal q o c e.1

theorem toQ_anti (x : ELab G q) : Anti q (toQ G q o x) := by
  intro i j
  by_cases h : G.Adj i j
  · have hij : i ≠ j := G.ne_of_adj h
    rw [toQ_adj G q o x h.symm, toQ_adj G q o x h, edgeOf_swap]
    by_cases hr : o.r i j
    · have hr' : ¬ o.r j i := (o.tourn i j hij).1 hr
      rw [if_neg hr', if_pos hr]
    · have hr' : o.r j i := by by_contra hr'; exact hr ((o.tourn i j hij).2 hr')
      rw [if_pos hr', if_neg hr, neg_neg]
  · rw [toQ_off G q o x (fun hh => h hh.symm), toQ_off G q o x h, neg_zero]

theorem ofQ_toQ (x : ELab G q) : ofQ G q o (toQ G q o x) = x := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ i j =>
    have hadj : G.Adj i j := G.mem_edgeSet.1 he
    have hij : i ≠ j := G.ne_of_adj hadj
    have hx : (⟨s(i, j), he⟩ : G.edgeSet) = edgeOf G hadj := rfl
    show orientVal q o (toQ G q o x) s(i, j) = x ⟨s(i, j), he⟩
    rw [orientVal_mk, hx]
    by_cases hr : o.r i j
    · rw [if_pos hr, toQ_adj G q o x hadj, if_pos hr]
    · have hr' : o.r j i := by by_contra hr'; exact hr ((o.tourn i j hij).2 hr')
      rw [if_neg hr, toQ_adj G q o x hadj.symm, if_pos hr', edgeOf_swap]

theorem toQ_ofQ_adj {c : QLab ι q} (hc : Anti q c) {i j : ι} (h : G.Adj i j) :
    toQ G q o (ofQ G q o c) i j = c i j := by
  rw [toQ_adj G q o _ h]
  show (if o.r i j then orientVal q o c s(i, j) else -orientVal q o c s(i, j)) = c i j
  rw [orientVal_mk]
  by_cases hr : o.r i j
  · rw [if_pos hr, if_pos hr]
  · rw [if_neg hr, if_neg hr, hc i j, neg_neg]

theorem toQ_ofQ {c : QLab ι q} (hc : Anti q c) (hoff : ∀ i j, ¬ G.Adj i j → c i j = 0) :
    toQ G q o (ofQ G q o c) = c := by
  funext i j
  by_cases h : G.Adj i j
  · exact toQ_ofQ_adj G q o hc h
  · rw [toQ_off G q o _ h, hoff i j h]

/-- **T2 (i).** Edge labelings are in bijection with the antisymmetric labelings on ordered pairs
that vanish off the edges. -/
def elabEquiv : ELab G q ≃ {c : QLab ι q // Anti q c ∧ ∀ i j, ¬ G.Adj i j → c i j = 0} where
  toFun x := ⟨toQ G q o x, toQ_anti G q o x, fun _ _ h => toQ_off G q o x h⟩
  invFun c := ofQ G q o c.1
  left_inv x := ofQ_toQ G q o x
  right_inv c := Subtype.ext (toQ_ofQ G q o c.2.1 c.2.2)

/-- **T2 (ii).** There are `q^m` edge labelings, `m` the number of edges. -/
theorem card_ELab : Fintype.card (ELab G q) = q ^ G.edgeFinset.card := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_14
  rw [Fintype.card_fun, ZMod.card, SimpleGraph.edgeFinset_card]

private theorem wm__gh_jkivilin_536f7510_14 : True := trivial

theorem toQ_add (x a : ELab G q) :
    toQ G q o (x + a) = addL q (toQ G q o x) (toQ G q o a) := by
  funext i j
  unfold addL
  by_cases h : G.Adj i j
  · rw [toQ_adj G q o _ h, toQ_adj G q o _ h, toQ_adj G q o _ h]
    by_cases hr : o.r i j
    · rw [if_pos hr, if_pos hr, if_pos hr, Pi.add_apply]
    · rw [if_neg hr, if_neg hr, if_neg hr, Pi.add_apply]; ring
  · rw [toQ_off G q o _ h, toQ_off G q o _ h, toQ_off G q o _ h, add_zero]

/-- The support of an edge labeling. -/
def esupp (a : ELab G q) : Finset G.edgeSet := univ.filter (fun e => a e ≠ 0)

theorem toQ_ne_zero_iff (a : ELab G q) {i j : ι} (h : G.Adj i j) :
    toQ G q o a i j ≠ 0 ↔ a (edgeOf G h) ≠ 0 := by
  rw [toQ_adj G q o a h]
  by_cases hr : o.r i j
  · rw [if_pos hr]
  · rw [if_neg hr, neg_ne_zero]

/-- **T2 (iv), part 1.** The support of `toQ a` has as many edges as the support of `a`. -/
theorem suppQ_toQ (a : ELab G q) : (suppQ G q (toQ G q o a)).card = (esupp G q a).card := by
  classical
  symm
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · rintro ⟨e, hE⟩ he
    have hne : a ⟨e, hE⟩ ≠ 0 := (Finset.mem_filter.1 he).2
    clear he
    show e ∈ suppQ G q (toQ G q o a)
    unfold suppQ
    refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 hE, ?_⟩
    revert hE
    induction e using Sym2.ind with
    | _ i j =>
      intro hE hne
      have hadj : G.Adj i j := G.mem_edgeSet.1 hE
      exact ⟨i, j, rfl, hadj, (toQ_ne_zero_iff G q o a hadj).2 hne⟩
  · intro e1 _ e2 _ h; exact Subtype.ext h
  · intro e he
    unfold suppQ at he
    obtain ⟨_, i, j, hij, hadj, hne⟩ := Finset.mem_filter.1 he
    refine ⟨edgeOf G hadj, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (toQ_ne_zero_iff G q o a hadj).1 hne⟩, hij⟩

theorem suppQ_edge_congr {a a' : QLab ι q} (h : ∀ i j, G.Adj i j → a i j = a' i j) :
    suppQ G q a = suppQ G q a' := by
  classical
  unfold suppQ
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, i, j, hij, hadj, hne⟩
    exact ⟨he, i, j, hij, hadj, by rw [← h i j hadj]; exact hne⟩
  · rintro ⟨he, i, j, hij, hadj, hne⟩
    exact ⟨he, i, j, hij, hadj, by rw [h i j hadj]; exact hne⟩

/-- **T2 (iv), part 2.** For antisymmetric `a`, the edge labeling `ofQ a` has the same number of
supporting edges. -/
theorem esupp_ofQ {a : QLab ι q} (ha : Anti q a) :
    (esupp G q (ofQ G q o a)).card = (suppQ G q a).card := by
  rw [← suppQ_toQ G q o, suppQ_edge_congr G q (fun i j h => toQ_ofQ_adj G q o ha h)]

/-- **T2 (iii).** The decoder depends only on the values of a labeling on adjacent pairs. -/
theorem phaseDecoder_edge_congr [Nonempty ι] (L : ℕ) (α e : ι → ℂ) {c c' : QLab ι q}
    (h : ∀ i j, G.Adj i j → c i j = c' i j) :
    phaseDecoder G q L α e c = phaseDecoder G q L α e c' := by
  have hq : Quotient.mk (gaugeSetoidQ G q) c = Quotient.mk (gaugeSetoidQ G q) c' :=
    Quotient.sound (show (gaugeSetoidQ G q).r _ _ from
      ⟨fun _ => 0, fun i j hadj => by rw [← h i j hadj]; simp⟩)
  have hg : gaugeOfQ G q c = gaugeOfQ G q c' := by
    unfold gaugeOfQ
    apply choose_congr
    funext g
    apply propext
    rw [hq]
    constructor
    · intro hc i j hadj; rw [← h i j hadj]; exact hc i j hadj
    · intro hc i j hadj; rw [h i j hadj]; exact hc i j hadj
  unfold phaseDecoder
  rw [hq, hg]

/-- **T2 (iii).** `L`-goodness depends only on the values of a labeling on adjacent pairs. -/
theorem LGoodQ_edge_congr [Nonempty ι] (L : ℕ) (α e : ι → ℂ) {c c' : QLab ι q}
    (h : ∀ i j, G.Adj i j → c i j = c' i j) :
    LGoodQ G q L (phaseDecoder G q L α e) c ↔ LGoodQ G q L (phaseDecoder G q L α e) c' := by
  have key : ∀ a : QLab ι q, phaseDecoder G q L α e (addL q c a)
      = phaseDecoder G q L α e (addL q c' a) := fun a =>
    phaseDecoder_edge_congr G q L α e (fun i j hadj => by simp only [addL]; rw [h i j hadj])
  unfold LGoodQ
  simp only [key, phaseDecoder_edge_congr G q L α e h]

/-- The coboundary `B^T g` as an edge labeling (`g_tail - g_head` on each edge). -/
def cob (g : ι → ZMod q) : ELab G q := ofQ G q o (gaugeQ q g)

theorem gaugeQ_anti (g : ι → ZMod q) : Anti q (gaugeQ q g) := by
  intro i j; unfold gaugeQ; ring

theorem cob_tail (g : ι → ZMod q) {i j : ι} (h : G.Adj i j) (hr : o.r i j) :
    cob G q o g (edgeOf G h) = g i - g j := by
  show orientVal q o (gaugeQ q g) s(i, j) = g i - g j
  rw [orientVal_mk, if_pos hr]; rfl

theorem toQ_cob (g : ι → ZMod q) {i j : ι} (h : G.Adj i j) :
    toQ G q o (cob G q o g) i j = gaugeQ q g i j :=
  toQ_ofQ_adj G q o (gaugeQ_anti q g) h

/-- Xiao's (4.1) for a decoder on edge labelings: `s(x + B^T g) = s(x) + g` up to a constant. -/
def XEquiv (s : ELab G q → ι → ZMod q) : Prop :=
  ∀ (x : ELab G q) (g : ι → ZMod q), ∃ t : ZMod q, ∀ i, s (x + cob G q o g) i = s x i + g i + t

open Classical in
/-- Xiao's (4.2): `x` is `L`-good for `s` if for every `a` supported on at most `L` edges,
`s(x + a) - s(x)` agrees with a constant outside at most `n/20` vertices. -/
def XGood (L : ℕ) (s : ELab G q → ι → ZMod q) (x : ELab G q) : Prop :=
  ∀ a : ELab G q, (esupp G q a).card ≤ L → ∃ t : ZMod q,
    ((univ.filter (fun i => s (x + a) i - s x i ≠ t)).card : ℝ) ≤ (Fintype.card ι : ℝ) / 20

/-- The decoder on edge labelings induced by `phaseDecoder`. -/
def edgeDecoder [Nonempty ι] (L : ℕ) (α e : ι → ℂ) : ELab G q → ι → ZMod q :=
  fun x => phaseDecoder G q L α e (toQ G q o x)

/-- **T2: Xiao's (4.1) for the induced decoder**, on a connected graph, for every `(α, e)`. -/
theorem edgeDecoder_equivariant [Nonempty ι] (hG : G.Connected) (L : ℕ) (α e : ι → ℂ) :
    XEquiv G q o (edgeDecoder G q o L α e) := by
  intro x g
  obtain ⟨t, ht⟩ := phaseDecoder_equivariant G q hG L α e (toQ G q o x) g
  refine ⟨t, fun i => ?_⟩
  have h1 : edgeDecoder G q o L α e (x + cob G q o g)
      = phaseDecoder G q L α e (addL q (toQ G q o x) (gaugeQ q g)) := by
    unfold edgeDecoder
    rw [toQ_add]
    apply phaseDecoder_edge_congr
    intro i j hadj
    simp only [addL]
    rw [toQ_cob G q o g hadj]
  rw [h1, ht i]
  rfl

/-- **T2: Xiao's (4.2) for the induced decoder** is `LGoodQ` of the labeling on ordered pairs. -/
theorem XGood_iff [Nonempty ι] (L : ℕ) (α e : ι → ℂ) (x : ELab G q) :
    XGood G q L (edgeDecoder G q o L α e) x
      ↔ LGoodQ G q L (phaseDecoder G q L α e) (toQ G q o x) := by
  constructor
  · intro hx a ha hsupp
    have hcard : (esupp G q (ofQ G q o a)).card ≤ L := by
      rw [esupp_ofQ G q o ha]; exact hsupp
    obtain ⟨t, ht⟩ := hx (ofQ G q o a) hcard
    refine ⟨t, ?_⟩
    have hdec : edgeDecoder G q o L α e (x + ofQ G q o a)
        = phaseDecoder G q L α e (addL q (toQ G q o x) a) := by
      unfold edgeDecoder
      rw [toQ_add]
      apply phaseDecoder_edge_congr
      intro i j hadj
      simp only [addL]
      rw [toQ_ofQ_adj G q o ha hadj]
    rw [hdec] at ht
    exact ht
  · intro hx a ha
    obtain ⟨t, ht⟩ := hx (toQ G q o a) (toQ_anti G q o a) (by rw [suppQ_toQ]; exact ha)
    refine ⟨t, ?_⟩
    have hdec : edgeDecoder G q o L α e (x + a)
        = phaseDecoder G q L α e (addL q (toQ G q o x) (toQ G q o a)) := by
      unfold edgeDecoder
      rw [toQ_add]
    rw [hdec]
    exact ht

/-! ## T3. Corollary B1 in counting form: the premise of Xiao's Lemma 4.2 -/

open Classical in
/-- **Corollary B1, counting form (T3).** If at least `(1 - δS) q^m` edge labelings satisfy the
hypotheses of Theorem B with the right side of its bound at most `δF`, then some point `(α, θ)`
makes at least `(1 - δS - δF) q^m` of all `q^m` edge labelings `L`-good (Xiao (4.2)) for the
induced decoder. -/
theorem corollaryB1_count [Nonempty ι] (hq : 3 ≤ q) (L : ℕ) (Ω : Finset (ELab G q))
    {δS δF : ℝ} (hδF : 0 ≤ δF) (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, HypB G q L δF (toQ G q o x)) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      (1 - δS - δF) * (q : ℝ) ^ G.edgeFinset.card
        ≤ ((univ.filter (fun x => XGood G q L
            (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) x)).card : ℝ) := by
  obtain ⟨ω, hω⟩ := exists_point_few_bad (probB unifAngle) Ω
    (fun x => {ω : (ι ⊕ ι → ℝ) × (ι → ℝ) | ¬ LGoodQ G q L
      (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) (toQ G q o x)})
    hδF (fun x hx => prob_bad_le G q hq (hΩ x hx))
  refine ⟨ω, ?_⟩
  set dec := edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i)) with hdec
  set P : ELab G q → Prop := fun x => LGoodQ G q L
      (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) (toQ G q o x) with hP
  have hbad : ((Ω.filter (fun x => ¬ P x)).card : ℝ) ≤ δF * Ω.card := by
    simpa only [Set.mem_setOf_eq] using hω
  have hsplit := Finset.card_filter_add_card_filter_not (s := Ω) P
  have hsplitR : ((Ω.filter P).card : ℝ) + ((Ω.filter (fun x => ¬ P x)).card : ℝ) = Ω.card := by
    exact_mod_cast hsplit
  have hsub : Ω.filter P ⊆ univ.filter (fun x => XGood G q L dec x) := by
    intro x hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact (XGood_iff G q o L _ _ x).2 (Finset.mem_filter.1 hx).2
  have hsubR : ((Ω.filter P).card : ℝ) ≤ ((univ.filter (fun x => XGood G q L dec x)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hΩle : (Ω.card : ℝ) ≤ (q : ℝ) ^ G.edgeFinset.card := by
    have h1 := Finset.card_le_univ Ω
    rw [card_ELab] at h1
    exact_mod_cast h1
  have h2 : δF * Ω.card ≤ δF * (q : ℝ) ^ G.edgeFinset.card := mul_le_mul_of_nonneg_left hΩle hδF
  nlinarith

open Classical in
/-- **The premise of Xiao's Lemma 4.2 (T3).** If at least `(1 - δS) q^m` edge labelings satisfy the
hypotheses of Theorem B with bound `δF`, and `δS + δF ≤ 1/2`, then for some `(α, θ)` the induced
decoder on `(Z/q)^E` is equivariant (Xiao (4.1)) and at least half of all `q^m` edge labelings
are `L`-good for it (Xiao (4.2)). `G` must be connected for (4.1). -/
theorem premise_lemma42 [Nonempty ι] (hq : 3 ≤ q) (hG : G.Connected) (L : ℕ)
    (Ω : Finset (ELab G q)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, HypB G q L δF (toQ G q o x)) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      XEquiv G q o (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) ∧
      (Fintype.card (ELab G q) : ℝ)
        ≤ 2 * ((univ.filter (fun x => XGood G q L
            (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) x)).card : ℝ) := by
  obtain ⟨ω, hω⟩ := corollaryB1_count G q o hq L Ω hδF hcard hΩ
  refine ⟨ω, edgeDecoder_equivariant G q o hG L _ _, ?_⟩
  rw [card_ELab]
  push_cast
  have hpos : (0 : ℝ) ≤ (q : ℝ) ^ G.edgeFinset.card := by positivity
  nlinarith

end Edge

/-! ## T5. Sharper constants -/

/-! ### T5 (a): the arc bound with `q` in place of `q + 1` -/

/-- **T5 (a).** For `θ` uniform on `(-π, π]` and any fixed `u`:
`P(e u is not at least β inside a sector) ≤ q β / π`. The bad set is `2π`-periodic, so its measure
in `(-π, π]` equals its measure in the window `(a, a + 2π]` that starts at the left end of an arc
(`isAddFundamentalDomain_Ioc`, `measure_set_eq`); that window meets exactly `q` arcs. -/
theorem arc_bound_q {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (u : ℂ) :
    unifAngle.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ q * β / Real.pi := by
  classical
  have hpi := Real.pi_pos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hrhs : 0 ≤ q * β / Real.pi := by positivity
  set B : Set ℝ := {θ | ¬ ∃ k : ℕ,
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_15
    |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} with hB
  by_cases hu : u = 0
  · have hempty : B = ∅ := by
      ext θ
      simp only [hB, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      refine ⟨0, ?_⟩
      rw [hu]; simp; linarith
    rw [hempty]; simpa using hrhs
  have hBm : MeasurableSet B := by
    have : B = ⋂ k : ℕ, {θ | Real.pi / q - β
        < |Complex.arg (eOf θ * u * (zeta q)⁻¹ ^ k)|} := by
      ext θ
      simp only [hB, Set.mem_setOf_eq, Set.mem_iInter, not_exists, not_le]
    rw [this]
    exact MeasurableSet.iInter (fun k => measurableSet_lt measurable_const
      (Complex.measurable_arg.comp ((measurable_eOf.mul_const _).mul_const _)).abs)
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have heOf : ∀ (n : ℤ) (θ : ℝ), eOf ((n : ℝ) * (2 * Real.pi) + θ) = eOf θ := by
    intro n θ
    unfold eOf
    rw [show (((n : ℝ) * (2 * Real.pi) + θ : ℝ) : ℂ) * Complex.I
        = (n : ℂ) * (2 * Real.pi * Complex.I) + (θ : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hinv : ∀ g : AddSubgroup.zmultiples (2 * Real.pi), (fun x => g +ᵥ x) ⁻¹' B = B := by
    rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
    ext θ
    simp only [Set.mem_preimage]
    change n • (2 * Real.pi) + θ ∈ B ↔ θ ∈ B
    rw [zsmul_eq_mul]
    simp only [hB, Set.mem_setOf_eq, heOf]
  haveI : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * Real.pi)) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  set φ := Complex.arg u with hφ
  set a : ℝ := Real.pi / q - φ - β with ha
  have hfd := (isAddFundamentalDomain_Ioc hT (-Real.pi)).measure_set_eq
    (isAddFundamentalDomain_Ioc hT a) hBm hinv
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hfd
  let c : ℕ → ℝ := fun j => (2 * (j : ℝ) + 1) * Real.pi / q - φ
  have hsub : B ∩ Set.Ioc a (a + 2 * Real.pi)
      ⊆ ⋃ j ∈ Finset.range q, Set.Ioo (c j - β) (c j + β) := by
    rintro θ ⟨hbad, hθ⟩
    have hex : ∃ j : ℤ, |θ + φ - (2 * (j : ℝ) + 1) * Real.pi / q| < β := by
      by_contra hno
      push_neg at hno
      exact hbad (good_angle hq hβ0 hβ hu θ hno)
    obtain ⟨j, hj⟩ := hex
    have hj' := abs_lt.1 hj
    have hθ1 := hθ.1
    have hθ2 := hθ.2
    have hj0 : 0 ≤ j := by
      by_contra hneg
      push_neg at hneg
      have hjle : (j : ℝ) ≤ -1 := by
        have : j ≤ -1 := by omega
        exact_mod_cast this
      have h2 : (2 * (j : ℝ) + 1) * Real.pi / q ≤ -Real.pi / q := by
        apply div_le_div_of_nonneg_right _ hqpos.le
        nlinarith
      have h3 : -Real.pi / q = -(Real.pi / q) := by ring
      linarith
    have hjq : j < q := by
      by_contra hge
      push_neg at hge
      have hjge : (q : ℝ) ≤ j := by exact_mod_cast hge
      have h2 : (2 * (q : ℝ) + 1) * Real.pi / q ≤ (2 * (j : ℝ) + 1) * Real.pi / q := by
        apply div_le_div_of_nonneg_right _ hqpos.le
        nlinarith
      have h3 : (2 * (q : ℝ) + 1) * Real.pi / q = 2 * Real.pi + Real.pi / q := by
        field_simp
      linarith
    refine Set.mem_iUnion₂.2 ⟨j.toNat, Finset.mem_range.2 (by omega), ?_⟩
    have hjn : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
    simp only [c, Set.mem_Ioo, hjn]
    constructor <;> linarith
  have hvol : volume (B ∩ Set.Ioc (-Real.pi) Real.pi) ≤ ENNReal.ofReal (q * (2 * β)) := by
    rw [hfd]
    calc volume (B ∩ Set.Ioc a (a + 2 * Real.pi))
        ≤ ∑ j ∈ Finset.range q, volume (Set.Ioo (c j - β) (c j + β)) :=
          le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _)
      _ = ENNReal.ofReal (q * (2 * β)) := by
          have : ∀ j ∈ Finset.range q,
              volume (Set.Ioo (c j - β) (c j + β)) = ENNReal.ofReal (2 * β) := by
            intro j _; rw [Real.volume_Ioo]; congr 1; ring
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hmeas : unifAngle B ≤ ENNReal.ofReal (q * β / Real.pi) := by
    unfold unifAngle
    rw [Measure.smul_apply, Measure.restrict_apply' measurableSet_Ioc, smul_eq_mul]
    calc ENNReal.ofReal (1 / (2 * Real.pi)) * volume (B ∩ Set.Ioc (-Real.pi) Real.pi)
        ≤ ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal (q * (2 * β)) := by gcongr
      _ = ENNReal.ofReal (q * β / Real.pi) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
  exact ENNReal.toReal_le_of_le_ofReal hrhs hmeas

/-! ### T5 (c): the union tail by `K` rotations -/

/-- Some rotation by a `K`-th root of unity has real part at least `|z| cos(π/K)`. -/
theorem exists_rot (K : ℕ) (hK : 1 ≤ K) (z : ℂ) :
    ∃ k ∈ Finset.range K, ‖z‖ * Real.cos (Real.pi / K)
      ≤ (Complex.exp (((-(2 * Real.pi * k / K)) : ℝ) * Complex.I) * z).re := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  set φ := Complex.arg z with hφ
  set k0 : ℤ := round (φ * K / (2 * Real.pi)) with hk0
  set d : ℝ := φ - 2 * Real.pi * k0 / K with hd
  have hdb : |d| ≤ Real.pi / K := by
    have hround := abs_sub_round (φ * K / (2 * Real.pi))
    have hfac : d = (φ * K / (2 * Real.pi) - k0) * (2 * Real.pi / K) := by
      rw [hd]; field_simp
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / K)]
    calc |φ * K / (2 * Real.pi) - k0| * (2 * Real.pi / K)
        ≤ (1 / 2) * (2 * Real.pi / K) := mul_le_mul_of_nonneg_right hround (by positivity)
      _ = Real.pi / K := by ring
  have hKz : (K : ℤ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  set r : ℤ := k0 % K with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hKz
  have hrK : r < K := Int.emod_lt_of_pos _ (by exact_mod_cast hK)
  set k : ℕ := r.toNat with hk
  have hkr : (k : ℤ) = r := Int.toNat_of_nonneg hr0
  set m : ℤ := k0 / K with hm
  have hk0eq : k0 = K * m + k := by
    rw [hkr, hr, hm]; exact (Int.mul_ediv_add_emod k0 K).symm
  refine ⟨k, Finset.mem_range.2 (by omega), ?_⟩
  have hz := Complex.norm_mul_exp_arg_mul_I z
  have hre : (Complex.exp (((-(2 * Real.pi * k / K)) : ℝ) * Complex.I) * z).re
      = ‖z‖ * Real.cos (φ - 2 * Real.pi * k / K) := by
    conv_lhs => rw [← hz]
    rw [show Complex.exp (((-(2 * Real.pi * k / K)) : ℝ) * Complex.I)
          * ((‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
        = (‖z‖ : ℂ) * Complex.exp (((φ - 2 * Real.pi * k / K : ℝ)) * Complex.I) by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
  have hshift : φ - 2 * Real.pi * k / K = d + (m : ℝ) * (2 * Real.pi) := by
    have hk0c : (k0 : ℝ) = K * m + k := by exact_mod_cast hk0eq
    rw [hd, hk0c]; field_simp; ring
  rw [hshift, Real.cos_add_int_mul_two_pi, ← Real.cos_abs d]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d)
    (div_le_self hpi.le (by exact_mod_cast hK)) hdb

private theorem wm__gh_jkivilin_536f7510_15 : True := trivial

theorem re_sum_alpha (y : ι → ℂ) (ω : ι ⊕ ι → ℝ) :
    (∑ i, alphaOf ω i * y i).re
      = ∑ k, (Sum.elim (fun i => (y i).re) (fun i => -(y i).im) : ι ⊕ ι → ℝ) k * ω k := by
  rw [Complex.re_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [alphaOf, Complex.mul_re]; ring

theorem sum_sq_cre (y : ι → ℂ) :
    ∑ k, (Sum.elim (fun i => (y i).re) (fun i => -(y i).im) : ι ⊕ ι → ℝ) k ^ 2
      = ∑ i, ‖y i‖ ^ 2 := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- One-sided tail of the real part: `P(Re ∑ α_i y_i ≥ ε) ≤ exp(-ε^2 / |y|^2)`. -/
theorem real_tail (y : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussMeasure ι).real {ω | ε ≤ (∑ i, alphaOf ω i * y i).re}
      ≤ Real.exp (-ε ^ 2 / ∑ i, ‖y i‖ ^ 2) := by
  have h := gaussian_linear_tail (κ := ι ⊕ ι) (1 / 2)
    (Sum.elim (fun i => (y i).re) (fun i => -(y i).im)) hε
  rw [sum_sq_cre] at h
  have hset : {ω : ι ⊕ ι → ℝ | ε ≤ (∑ i, alphaOf ω i * y i).re}
      = {ω | ε ≤ ∑ k, (Sum.elim (fun i => (y i).re) (fun i => -(y i).im) : ι ⊕ ι → ℝ) k * ω k} := by
    ext ω; simp only [Set.mem_setOf_eq, re_sum_alpha]
  rw [hset]
  refine le_trans h (le_of_eq ?_)
  congr 1
  push_cast
  by_cases hN : ∑ i, ‖y i‖ ^ 2 = 0
  · rw [hN]; simp
  · field_simp

/-- **T5 (c), the union tail by `K` rotations.** For `K ≥ 2`:
`P(|∑ α_i y_i| ≥ s) ≤ K exp(-(s cos(π/K))^2 / |y|^2)`. (`K = 4` gives 360's
`4 exp(-s^2 / (2 |y|^2))`; as `K` grows the exponent tends to the exact `s^2 / |y|^2`.) -/
theorem complex_tail_K (y : ι → ℂ) {s : ℝ} (hs : 0 ≤ s) (K : ℕ) (hK : 2 ≤ K) :
    (gaussMeasure ι).real {ω | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      ≤ K * Real.exp (-(s * Real.cos (Real.pi / K)) ^ 2 / ∑ i, ‖y i‖ ^ 2) := by
  classical
  have hpi := Real.pi_pos
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hcos : 0 ≤ Real.cos (Real.pi / K) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 < Real.pi / K := by positivity
      linarith
    · rw [div_le_div_iff_of_pos_left hpi hKpos (by norm_num)]
      exact_mod_cast hK
  set ε := s * Real.cos (Real.pi / K) with hεdef
  have hε : 0 ≤ ε := mul_nonneg hs hcos
  let w : ℕ → ℂ := fun k => Complex.exp (((-(2 * Real.pi * k / K)) : ℝ) * Complex.I)
  have hsub : {ω : ι ⊕ ι → ℝ | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      ⊆ ⋃ k ∈ Finset.range K, {ω | ε ≤ (∑ i, alphaOf ω i * (w k * y i)).re} := by
    intro ω hω
    obtain ⟨k, hk, hre⟩ := exists_rot K (by omega) (∑ i, alphaOf ω i * y i)
    refine Set.mem_iUnion₂.2 ⟨k, hk, ?_⟩
    show ε ≤ (∑ i, alphaOf ω i * (w k * y i)).re
    have : ∑ i, alphaOf ω i * (w k * y i) = w k * ∑ i, alphaOf ω i * y i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]
    exact le_trans (mul_le_mul_of_nonneg_right hω hcos) hre
  have hnorm : ∀ k, ∑ i, ‖w k * y i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    intro k
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc (gaussMeasure ι).real {ω | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      ≤ (gaussMeasure ι).real
          (⋃ k ∈ Finset.range K, {ω | ε ≤ (∑ i, alphaOf ω i * (w k * y i)).re}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.range K,
          (gaussMeasure ι).real {ω | ε ≤ (∑ i, alphaOf ω i * (w k * y i)).re} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range K, Real.exp (-ε ^ 2 / ∑ i, ‖y i‖ ^ 2) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have := real_tail (fun i => w k * y i) hε
        rw [hnorm k] at this
        exact this
    _ = K * Real.exp (-ε ^ 2 / ∑ i, ‖y i‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### T5 (b): the small ball with constant `1` in place of `4/π` -/

open SP360H in
/-- For `∑ |y_i|^2 = 1` the real and imaginary parts of `∑ α_i y_i` are independent `N(0, 1/2)`:
the event `|∑ α_i y_i| < h` has the probability of the disc of radius `h` under that product law. -/
theorem disc_law (y : ι → ℂ) (hy : ∑ i, ‖y i‖ ^ 2 = 1) {h : ℝ} (hh : 0 ≤ h) :
    (gaussMeasure ι) {ω | ‖∑ i, alphaOf ω i * y i‖ < h}
      = ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))
          {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < h ^ 2} := by
  classical
  have hμ : gaussMeasure ι = gpi (ι ⊕ ι) (1 / 2) := rfl
  let cRe : ι ⊕ ι → ℝ := Sum.elim (fun i => (y i).re) (fun i => -(y i).im)
  let cIm : ι ⊕ ι → ℝ := Sum.elim (fun i => (y i).im) (fun i => (y i).re)
  have hRe : ∀ ω : ι ⊕ ι → ℝ, (∑ i, alphaOf ω i * y i).re = ∑ k, cRe k * ω k := by
    intro ω
    rw [Complex.re_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [alphaOf, cRe, Complex.mul_re]; ring
  have hIm : ∀ ω : ι ⊕ ι → ℝ, (∑ i, alphaOf ω i * y i).im = ∑ k, cIm k * ω k := by
    intro ω
    rw [Complex.im_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [alphaOf, cIm, Complex.mul_im]; ring
  have hnRe : ∑ k, cRe k ^ 2 = 1 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← hy]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [cRe, Sum.elim_inl, Sum.elim_inr]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_16
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnIm : ∑ k, cIm k ^ 2 = 1 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← hy]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [cIm, Sum.elim_inl, Sum.elim_inr]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have horth : ∑ k, cRe k * cIm k = 0 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    simp only [cRe, cIm, Sum.elim_inl, Sum.elim_inr]; ring
  set X : (ι ⊕ ι → ℝ) → ℝ := fun ω => ∑ k, cRe k * ω k with hX
  set Y : (ι ⊕ ι → ℝ) → ℝ := fun ω => ∑ k, cIm k * ω k with hY
  have hXm : Measurable X :=
    Finset.measurable_sum _ (fun k _ => (measurable_const (a := cRe k)).mul (measurable_pi_apply k))
  have hYm : Measurable Y :=
    Finset.measurable_sum _ (fun k _ => (measurable_const (a := cIm k)).mul (measurable_pi_apply k))
  have hind : IndepFun X Y (gaussMeasure ι) := by rw [hμ]; exact indep_lin (1 / 2) cRe cIm horth
  have hlawX : (gaussMeasure ι).map X = gaussianReal 0 (1 / 2) := by
    rw [hμ]; exact law_lin (1 / 2) cRe hnRe
  have hlawY : (gaussMeasure ι).map Y = gaussianReal 0 (1 / 2) := by
    rw [hμ]; exact law_lin (1 / 2) cIm hnIm
  have hjoint : (gaussMeasure ι).map (fun ω => (X ω, Y ω))
      = (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hind,
      hlawX, hlawY]
  set D : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < h ^ 2} with hD
  have hDm : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have hlt : ∀ a b : ℝ, (‖(⟨a, b⟩ : ℂ)‖ < h ↔ a ^ 2 + b ^ 2 < h ^ 2) := by
    intro a b
    have hn : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h0 := norm_nonneg (⟨a, b⟩ : ℂ)
    constructor
    · intro hl; nlinarith
    · intro hl; by_contra hge; push_neg at hge; nlinarith
  have hset : {ω | ‖∑ i, alphaOf ω i * y i‖ < h} = (fun ω => (X ω, Y ω)) ⁻¹' D := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hD]
    have hXω : X ω = (∑ i, alphaOf ω i * y i).re := (hRe ω).symm
    have hYω : Y ω = (∑ i, alphaOf ω i * y i).im := (hIm ω).symm
    rw [hXω, hYω]
    have := hlt (∑ i, alphaOf ω i * y i).re (∑ i, alphaOf ω i * y i).im
    rwa [Complex.eta] at this
  have hP : (gaussMeasure ι) {ω | ‖∑ i, alphaOf ω i * y i‖ < h}
      = ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) D := by
    rw [hset, ← hjoint, Measure.map_apply (hXm.prodMk hYm) hDm]
  exact hP

/-- **T5 (b).** For `α` with independent `N(0, 1/2)` real and imaginary parts and
`∑ |y_i|^2 = 1`: `P(|∑ α_i y_i| < h) ≤ h^2`. The joint density of the real and imaginary parts
is at most `1/π`; the disc of radius `h` has area `π h^2`. -/
theorem small_ball_sq (y : ι → ℂ) (hy : ∑ i, ‖y i‖ ^ 2 = 1) {h : ℝ} (hh : 0 ≤ h) :
    (gaussMeasure ι).real {ω | ‖∑ i, alphaOf ω i * y i‖ < h} ≤ h ^ 2 := by
  have hpi := Real.pi_pos
  have hP := disc_law y hy hh
  set D : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < h ^ 2} with hD
  have hDm : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have hlt : ∀ a b : ℝ, (‖(⟨a, b⟩ : ℂ)‖ < h ↔ a ^ 2 + b ^ 2 < h ^ 2) := by
    intro a b
    have hn : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h0 := norm_nonneg (⟨a, b⟩ : ℂ)
    constructor
    · intro hl; nlinarith
    · intro hl; by_contra hge; push_neg at hge; nlinarith
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hpdf : ∀ x, gaussianPDFReal 0 (1 / 2) x ≤ (Real.sqrt Real.pi)⁻¹ := by
    intro x
    rw [gaussianPDFReal]
    have h1 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 / 2 : ℝ≥0) : ℝ))) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [sq_nonneg (x - 0)]
      · positivity
    have h2 : Real.sqrt (2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ)) = Real.sqrt Real.pi := by
      congr 1; push_cast; ring
    rw [h2]
    exact mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) h1
  have hdens : ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) D
      ≤ ENNReal.ofReal (1 / Real.pi) * volume D := by
    rw [gaussianReal_of_var_ne_zero 0 hv,
      prod_withDensity (measurable_gaussianPDF 0 _) (measurable_gaussianPDF 0 _),
      withDensity_apply _ hDm]
    calc ∫⁻ p in D, gaussianPDF 0 (1 / 2) p.1 * gaussianPDF 0 (1 / 2) p.2 ∂(volume.prod volume)
        ≤ ∫⁻ _p in D, ENNReal.ofReal (1 / Real.pi) ∂(volume.prod volume) := by
          apply lintegral_mono
          intro p
          unfold gaussianPDF
          dsimp only
          rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 _ _)]
          apply ENNReal.ofReal_le_ofReal
          have hs : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ = 1 / Real.pi := by
            rw [← mul_inv, Real.mul_self_sqrt hpi.le, one_div]
          rw [← hs]
          exact mul_le_mul (hpdf p.1) (hpdf p.2) (gaussianPDFReal_nonneg 0 _ _)
            (inv_nonneg.2 (Real.sqrt_nonneg _))
      _ = ENNReal.ofReal (1 / Real.pi) * volume D := by
          rw [setLIntegral_const, Measure.volume_eq_prod]
  have harea : volume D = ENNReal.ofReal h ^ 2 * NNReal.pi := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' D = Metric.ball (0 : ℂ) h := by
      ext z
      simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, hD, Set.mem_setOf_eq,
        Metric.mem_ball, dist_zero_right]
      have := hlt z.re z.im
      simpa using this.symm
    rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage hDm.nullMeasurableSet, hpre,
      Complex.volume_ball]
  have hfinal : (gaussMeasure ι) {ω | ‖∑ i, alphaOf ω i * y i‖ < h} ≤ ENNReal.ofReal (h ^ 2) := by
    rw [hP]
    refine le_trans hdens (le_of_eq ?_)
    rw [harea, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_pow hh,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg h) hfinal

/-- **T5 (b) for `H(v)`.** If `|v| = 1` then `P(|H(α, v)| < h0) ≤ h0^2`. -/
theorem small_ball_H_sq (q : ℕ) [NeZero q] (v : ι → ℂ) (hv1 : nsq v = 1) {h0 : ℝ} (hh0 : 0 ≤ h0) :
    (gaussMeasure ι).real {x | ‖H q (alphaOf x) v‖ < h0} ≤ h0 ^ 2 := by
  have hy : ∑ i, ‖Jq q (v i)‖ ^ 2 = 1 := by
    rw [← hv1]; unfold nsq
    exact Finset.sum_congr rfl (fun i _ => by rw [norm_Jq])
  exact small_ball_sq (fun i => Jq q (v i)) hy hh0

/-! ### T5 (b) exact: the law of `|Z|^2` for a standard complex Gaussian, and the exact tail -/

/-- For independent `X, Y ~ N(0, 1/2)`: `P(X^2 + Y^2 < h^2) = 1 - exp(-h^2)` (polar coordinates). -/
theorem gauss2_disc {h : ℝ} (hh : 0 ≤ h) :
    ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < h ^ 2}
      = ENNReal.ofReal (1 - Real.exp (-h ^ 2)) := by
  have hpi := Real.pi_pos
  set D : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < h ^ 2} with hD
  have hDm : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hpdf : ∀ x, gaussianPDFReal 0 (1 / 2) x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
    intro x
    rw [gaussianPDFReal]
    have h1 : Real.sqrt (2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ)) = Real.sqrt Real.pi := by
      congr 1; push_cast; ring
    have h2 : -(x - 0) ^ 2 / (2 * ((1 / 2 : ℝ≥0) : ℝ)) = -x ^ 2 := by
      push_cast; ring
    rw [h1, h2]
  set f : ℝ × ℝ → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) with hf
  have hprod : ∀ p : ℝ × ℝ, gaussianPDF 0 (1 / 2) p.1 * gaussianPDF 0 (1 / 2) p.2 = f p := by
    intro p
    unfold gaussianPDF
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 _ _), hpdf, hpdf]
    congr 1
    have hs : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ = Real.pi⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpi.le]
    rw [show -(p.1 ^ 2 + p.2 ^ 2) = -p.1 ^ 2 + -p.2 ^ 2 by ring, Real.exp_add, ← hs]
    ring
  rw [gaussianReal_of_var_ne_zero 0 hv,
    prod_withDensity (measurable_gaussianPDF 0 _) (measurable_gaussianPDF 0 _),
    withDensity_apply _ hDm, ← Measure.volume_eq_prod]
  simp only [hprod]
  rw [← lintegral_indicator hDm, ← lintegral_comp_polarCoord_symm]
  set G : ℝ → ℝ := fun r => r * (Real.pi⁻¹ * Real.exp (-r ^ 2)) with hG
  have hGm : Measurable G := by fun_prop
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  have hcongr : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • D.indicator f (polarCoord.symm p)
        = (Set.Iio h).indicator (fun r => ENNReal.ofReal (G r)) p.1 := by
    intro p hp
    rw [htarget] at hp
    have hr : 0 < p.1 := hp.1
    have hsymm : polarCoord.symm p = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := rfl
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq p.2
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [this, mul_one]
    have hiff : p.1 ^ 2 < h ^ 2 ↔ p.1 < h := by
      constructor
      · intro hl; by_contra hge; push_neg at hge; nlinarith
      · intro hl; nlinarith
    rw [hsymm, smul_eq_mul]
    by_cases hlt : p.1 < h
    · have hmem : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ D := by
        simp only [hD, Set.mem_setOf_eq]; rw [hsq]; exact hiff.2 hlt
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show p.1 ∈ Set.Iio h from hlt)]
      simp only [hf, hG]
      rw [hsq, ← ENNReal.ofReal_mul hr.le]
    · have hmem : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∉ D := by
        simp only [hD, Set.mem_setOf_eq]; rw [hsq]; exact fun h' => hlt (hiff.1 h')
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (show p.1 ∉ Set.Iio h from hlt),
        mul_zero]
  rw [setLIntegral_congr_fun (by rw [htarget]; exact measurableSet_Ioi.prod measurableSet_Ioo)
    hcongr, htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hgm : Measurable (fun r : ℝ => (Set.Iio h).indicator (fun r => ENNReal.ofReal (G r)) r) :=
    (ENNReal.measurable_ofReal.comp hGm).indicator measurableSet_Iio
  rw [lintegral_prod (fun z : ℝ × ℝ => (Set.Iio h).indicator (fun r => ENNReal.ofReal (G r)) z.1)
    (hgm.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const _ hgm, lintegral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
  have hint : IntegrableOn G (Set.Ioo 0 h) :=
    ((by fun_prop : Continuous G).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 h)] G := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have : 0 < r := hr.1
    simp only [Pi.zero_apply, hG]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hh]
  have hderiv : ∀ x ∈ Set.uIcc 0 h,
      HasDerivAt (fun r => -(Real.pi⁻¹ / 2) * Real.exp (-r ^ 2)) (G x) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => -r ^ 2) (-(2 * x)) x := by
      have h0 := (hasDerivAt_pow 2 x).neg
      have hfun : (-fun r : ℝ => r ^ 2) = fun r : ℝ => -r ^ 2 := by
        funext r; simp
      rw [hfun] at h0
      simpa using h0
    have h2 := (h1.exp).const_mul (-(Real.pi⁻¹ / 2))
    refine h2.congr_deriv ?_
    simp only [hG]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous G).intervalIntegrable 0 h)]
  have hexp : Real.exp (-h ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg h])
  rw [← ENNReal.ofReal_mul (by
    simp only [neg_mul, sub_neg_eq_add]
    have : Real.exp (-(0 : ℝ) ^ 2) = 1 := by simp
    rw [this]
    have hpinv : 0 < Real.pi⁻¹ / 2 := by positivity
    nlinarith)]
  congr 1
  have : Real.exp (-(0 : ℝ) ^ 2) = 1 := by simp
  rw [this]
  field_simp
  ring

/-- **T5 (b), exact.** For `∑ |y_i|^2 = 1`: `P(|∑ α_i y_i| < h) = 1 - exp(-h^2)`. -/
theorem small_ball_exact (y : ι → ℂ) (hy : ∑ i, ‖y i‖ ^ 2 = 1) {h : ℝ} (hh : 0 ≤ h) :
    (gaussMeasure ι).real {ω | ‖∑ i, alphaOf ω i * y i‖ < h} = 1 - Real.exp (-h ^ 2) := by
  have hexp : Real.exp (-h ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg h])
  rw [measureReal_def, disc_law y hy hh, gauss2_disc hh, ENNReal.toReal_ofReal (by linarith)]

/-- **T5 (b), exact, for `H(v)`.** If `|v| = 1` then `P(|H(α, v)| < h0) = 1 - exp(-h0^2)`. -/
theorem small_ball_H_exact (q : ℕ) [NeZero q] (v : ι → ℂ) (hv1 : nsq v = 1) {h0 : ℝ}
    (hh0 : 0 ≤ h0) :
    (gaussMeasure ι).real {x | ‖H q (alphaOf x) v‖ < h0} = 1 - Real.exp (-h0 ^ 2) := by
  have hy : ∑ i, ‖Jq q (v i)‖ ^ 2 = 1 := by
    rw [← hv1]; unfold nsq
    exact Finset.sum_congr rfl (fun i _ => by rw [norm_Jq])
  exact small_ball_exact (fun i => Jq q (v i)) hy hh0

/-- **The exact tail** (subsumes T5 (c)): `P(|∑ α_i y_i| ≥ s) = exp(-s^2 / |y|^2)` for `y ≠ 0`. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_17
theorem complex_tail_exact (y : ι → ℂ) (hN : 0 < ∑ i, ‖y i‖ ^ 2) {s : ℝ} (hs : 0 ≤ s) :
    (gaussMeasure ι).real {ω | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      = Real.exp (-s ^ 2 / ∑ i, ‖y i‖ ^ 2) := by
  set N := ∑ i, ‖y i‖ ^ 2 with hNdef
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  set y' : ι → ℂ := fun i => ((Real.sqrt N)⁻¹ : ℝ) * y i with hy'
  have hy1 : ∑ i, ‖y' i‖ ^ 2 = 1 := by
    have : ∀ i, ‖y' i‖ ^ 2 = (Real.sqrt N)⁻¹ ^ 2 * ‖y i‖ ^ 2 := by
      intro i
      rw [hy', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsN), mul_pow]
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum, ← hNdef, inv_pow,
      Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  have hscale : ∀ ω : ι ⊕ ι → ℝ,
      ‖∑ i, alphaOf ω i * y i‖ = Real.sqrt N * ‖∑ i, alphaOf ω i * y' i‖ := by
    intro ω
    have : ∑ i, alphaOf ω i * y' i = ((Real.sqrt N)⁻¹ : ℝ) * ∑ i, alphaOf ω i * y i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [hy']; ring)
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsN), ← mul_assoc,
      mul_inv_cancel₀ hsN.ne', one_mul]
  have hset : {ω : ι ⊕ ι → ℝ | s ≤ ‖∑ i, alphaOf ω i * y i‖}
      = {ω | ‖∑ i, alphaOf ω i * y' i‖ < s / Real.sqrt N}ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_lt, hscale ω]
    rw [div_le_iff₀ hsN, mul_comm]
  have hm : MeasurableSet {ω : ι ⊕ ι → ℝ | ‖∑ i, alphaOf ω i * y' i‖ < s / Real.sqrt N} :=
    measurableSet_lt (measurable_norm.comp (Finset.measurable_sum _
      (fun i _ => (measurable_alphaOf_apply i).mul_const _))) measurable_const
  have hsq : (s / Real.sqrt N) ^ 2 = s ^ 2 / N := by rw [div_pow, Real.sq_sqrt hN.le]
  rw [hset, measureReal_compl hm, probReal_univ,
    small_ball_exact y' hy1 (div_nonneg hs hsN.le), hsq, neg_div]
  ring

/-- The union bound with the exact tail. -/
theorem EU_union_exact (q : ℕ) [NeZero q] {T : Type} (S : Finset T) (u : T → ι → ℂ) (v : ι → ℂ)
    {η2 s : ℝ} (hη : 0 < η2) (hs : 0 < s) (hclose : ∀ a ∈ S, nsq (u a - v) ≤ η2) :
    (gaussMeasure ι).real {ω | ∃ a ∈ S, s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      ≤ S.card * Real.exp (-s ^ 2 / ((1 + 2 * (q : ℝ)) ^ 2 * η2)) := by
  classical
  have hone : ∀ a ∈ S, (gaussMeasure ι).real {ω | s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      ≤ Real.exp (-s ^ 2 / ((1 + 2 * (q : ℝ)) ^ 2 * η2)) := by
    intro a ha
    set N : ℝ := ∑ i, ‖Jq q (u a i) - Jq q (v i)‖ ^ 2 with hN
    have hNle : N ≤ (1 + 2 * (q : ℝ)) ^ 2 * η2 :=
      le_trans (Jq_diff_nsq q (u a) v) (mul_le_mul_of_nonneg_left (hclose a ha) (sq_nonneg _))
    have hN0 : 0 ≤ N := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hset : {ω : ι ⊕ ι → ℝ | s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
        = {ω | s ≤ ‖∑ i, alphaOf ω i * (Jq q (u a i) - Jq q (v i))‖} := by
      ext ω; simp only [Set.mem_setOf_eq, H_sub]
    rw [hset]
    by_cases hNz : N = 0
    · have hy : ∀ i, Jq q (u a i) - Jq q (v i) = 0 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 hNz i
          (Finset.mem_univ i)
        simpa using this
      have hempty : {ω : ι ⊕ ι → ℝ | s ≤ ‖∑ i, alphaOf ω i * (Jq q (u a i) - Jq q (v i))‖}
          = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        simp [hy, hs]
      rw [hempty]; simp
      positivity
    · have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNz)
      rw [complex_tail_exact (fun i => Jq q (u a i) - Jq q (v i)) hNpos hs.le]
      apply Real.exp_le_exp.2
      rw [← hN, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hNpos hNle
  have hset : {ω : ι ⊕ ι → ℝ | ∃ a ∈ S, s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      = ⋃ a ∈ S, {ω | s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖} := by
    ext ω; simp
  rw [hset]
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  calc ∑ a ∈ S, (gaussMeasure ι).real {ω | s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      ≤ ∑ _a ∈ S, Real.exp (-s ^ 2 / ((1 + 2 * (q : ℝ)) ^ 2 * η2)) := Finset.sum_le_sum hone
    _ = S.card * Real.exp (-s ^ 2 / ((1 + 2 * (q : ℝ)) ^ 2 * η2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ### T5 (d): the count `(1 + (q - 1) m)^L` -/

section Count

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q]

/-- The edge labelings supported on at most `L` edges. -/
def EPert (L : ℕ) : Finset (ELab G q) := univ.filter (fun a => (esupp G q a).card ≤ L)

/-- A code: `L` entries, each empty or an edge with a nonzero value. -/
abbrev ECode (L : ℕ) := Fin L → Option (G.edgeSet × {z : ZMod q // z ≠ 0})

/-- The value at the edge `e` of one entry of a code. -/
def ecodeTerm (t : Option (G.edgeSet × {z : ZMod q // z ≠ 0})) (e : G.edgeSet) : ZMod q :=
  match t with
  | none => 0
  | some (e', z) => if e' = e then z.1 else 0

/-- The edge labeling of a code. -/
def edecode (L : ℕ) (t : ECode G q L) : ELab G q := fun e => ∑ k, ecodeTerm G q (t k) e

private theorem wm__gh_jkivilin_536f7510_17 : True := trivial

theorem exists_ecode {L : ℕ} {a : ELab G q} (ha : (esupp G q a).card ≤ L) :
    ∃ t : ECode G q L, edecode G q L t = a := by
  classical
  have hcard : Fintype.card {e // e ∈ esupp G q a} ≤ Fintype.card (Fin L) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact ha
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hne : ∀ e : {e // e ∈ esupp G q a}, a e.1 ≠ 0 := fun e => (Finset.mem_filter.1 e.2).2
  let t : ECode G q L := fun k =>
    if h : ∃ e, emb e = k then
      some ((Classical.choose h).1, ⟨a (Classical.choose h).1, hne _⟩)
    else none
  have ht_emb : ∀ e, t (emb e) = some (e.1, ⟨a e.1, hne e⟩) := by
    intro e
    have h : ∃ e', emb e' = emb e := ⟨e, rfl⟩
    have hc : Classical.choose h = e := emb.injective (Classical.choose_spec h)
    simp only [t, dif_pos h, hc]
  have ht_none : ∀ k, (¬ ∃ e, emb e = k) → t k = none := by
    intro k hk; simp only [t, dif_neg hk]
  refine ⟨t, funext fun e => ?_⟩
  unfold edecode
  have hother : ∀ e' : {e // e ∈ esupp G q a}, e'.1 ≠ e → ecodeTerm G q (t (emb e')) e = 0 := by
    intro e' hne'
    rw [ht_emb e']
    simp [ecodeTerm, hne']
  by_cases hmem : e ∈ esupp G q a
  · rw [Finset.sum_eq_single (emb ⟨e, hmem⟩)]
    · rw [ht_emb]; simp [ecodeTerm]
    · intro k _ hk
      by_cases hex : ∃ e', emb e' = k
      · obtain ⟨e', rfl⟩ := hex
        apply hother e'
        intro heq
        apply hk
        congr 1
        exact Subtype.ext heq
      · rw [ht_none k hex]; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hzero : a e = 0 := by
      by_contra h; exact hmem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [hzero]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hex : ∃ e', emb e' = k
    · obtain ⟨e', rfl⟩ := hex
      apply hother e'
      intro heq; apply hmem; rw [← heq]; exact e'.2
    · rw [ht_none k hex]; rfl

theorem card_nonzero : Fintype.card {z : ZMod q // z ≠ 0} = q - 1 := by
  have h := Fintype.card_subtype_compl (fun z : ZMod q => z = 0)
  simp only [Fintype.card_subtype_eq, ZMod.card] at h
  rw [← h]

/-- **T5 (d).** At most `(1 + (q - 1) m)^L` edge labelings are supported on at most `L` edges. -/
theorem card_EPert (L : ℕ) :
    (EPert G q L).card ≤ (1 + G.edgeFinset.card * (q - 1)) ^ L := by
  classical
  have hsub : EPert G q L ⊆ (univ : Finset (ECode G q L)).image (edecode G q L) := by
    intro a ha
    obtain ⟨t, ht⟩ := exists_ecode G q (Finset.mem_filter.1 ha).2
    exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, ht⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    card_nonzero, ← SimpleGraph.edgeFinset_card]
  ring

end Count

/-! ### Theorem B with the union term as a hypothesis, and with all four sharper constants -/

section Sharp

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q]

/-- The union bound with the tail of `complex_tail_K`. -/
theorem EU_union_K {T : Type} (S : Finset T) (u : T → ι → ℂ) (v : ι → ℂ) {η2 s : ℝ}
    (hη : 0 < η2) (hs : 0 < s) (hclose : ∀ a ∈ S, nsq (u a - v) ≤ η2) (K : ℕ) (hK : 2 ≤ K) :
    (gaussMeasure ι).real {ω | ∃ a ∈ S, s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      ≤ S.card * (K * Real.exp (-(s * Real.cos (Real.pi / K)) ^ 2
          / ((1 + 2 * (q : ℝ)) ^ 2 * η2))) := by
  classical
  have hone : ∀ a ∈ S, (gaussMeasure ι).real {ω | s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      ≤ K * Real.exp (-(s * Real.cos (Real.pi / K)) ^ 2 / ((1 + 2 * (q : ℝ)) ^ 2 * η2)) := by
    intro a ha
    set N : ℝ := ∑ i, ‖Jq q (u a i) - Jq q (v i)‖ ^ 2 with hN
    have hNle : N ≤ (1 + 2 * (q : ℝ)) ^ 2 * η2 :=
      le_trans (Jq_diff_nsq q (u a) v) (mul_le_mul_of_nonneg_left (hclose a ha) (sq_nonneg _))
    have hN0 : 0 ≤ N := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hset : {ω : ι ⊕ ι → ℝ | s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
        = {ω | s ≤ ‖∑ i, alphaOf ω i * (Jq q (u a i) - Jq q (v i))‖} := by
      ext ω; simp only [Set.mem_setOf_eq, H_sub]
    rw [hset]
    by_cases hNz : N = 0
    · have hy : ∀ i, Jq q (u a i) - Jq q (v i) = 0 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 hNz i
          (Finset.mem_univ i)
        simpa using this
      have hempty : {ω : ι ⊕ ι → ℝ | s ≤ ‖∑ i, alphaOf ω i * (Jq q (u a i) - Jq q (v i))‖}
          = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        simp [hy, hs]
      rw [hempty]; simp
      positivity
    · have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNz)
      refine le_trans (complex_tail_K (fun i => Jq q (u a i) - Jq q (v i)) hs.le K hK) ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.2
      rw [← hN, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hNpos hNle
  have hset : {ω : ι ⊕ ι → ℝ | ∃ a ∈ S, s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      = ⋃ a ∈ S, {ω | s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖} := by
    ext ω; simp
  rw [hset]
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  calc ∑ a ∈ S, (gaussMeasure ι).real {ω | s ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
      ≤ ∑ _a ∈ S, K * Real.exp (-(s * Real.cos (Real.pi / K)) ^ 2
          / ((1 + 2 * (q : ℝ)) ^ 2 * η2)) := Finset.sum_le_sum hone
    _ = S.card * (K * Real.exp (-(s * Real.cos (Real.pi / K)) ^ 2
          / ((1 + 2 * (q : ℝ)) ^ 2 * η2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- `prob_bound` with the union term `pU` as a hypothesis (`hEU`). -/
theorem prob_bound_gen [Nonempty ι] {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (ee : Θ → ℂ) (hee : Measurable ee)
    (L : ℕ) (c : QLab ι q) (v : ι → ℂ) {h0 β p t0 pH pU : ℝ}
    (ht0 : 0 ≤ t0) (hpH : 0 ≤ pH) (hpU : 0 ≤ pU)
    (hSB : (gaussMeasure ι).real {x | ‖H q (alphaOf x) v‖ < h0} ≤ pH)
    {T : Type} (S : Finset T) (u : T → ι → ℂ)
    (hcov : ∀ a ∈ Pert G q L, ∃ t ∈ S, uSel G q L c v a = u t)
    (hEU : (gaussMeasure ι).real {x | ∃ t ∈ S,
      h0 * Real.sin (q * β / 2) ≤ ‖H q (alphaOf x) (u t) - H q (alphaOf x) v‖} ≤ pU)
    (hARC : ∀ u : ℂ, ν.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (ee θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ p) :
    probB ν {ω | ¬ GoodEvent G q L c v h0 β (p + t0) (alphaOf ω.1) (fun i => ee (ω.2 i))}
      ≤ ENNReal.ofReal (pH + pU + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) := by
  set μ := gaussMeasure ι with hμ
  set πν := Measure.pi (fun _ : ι => ν) with hπ
  set s := h0 * Real.sin (q * β / 2) with hs
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set A1 : Set (ι ⊕ ι → ℝ) := {x | ‖H q (alphaOf x) v‖ < h0} with hA1
  set A2 : Set (ι ⊕ ι → ℝ) :=
    {x | ∃ t ∈ S, s ≤ ‖H q (alphaOf x) (u t) - H q (alphaOf x) v‖} with hA2
  let bad : ι → (ι ⊕ ι → ℝ) × (ι → Θ) → Prop := fun i ω => ¬ ∃ k : ℕ,
    |Complex.arg (ee (ω.2 i) * (gammaExp q (alphaOf ω.1) v * v i) * (zeta q)⁻¹ ^ k)|
      ≤ Real.pi / q - β
  set B3 : Set ((ι ⊕ ι → ℝ) × (ι → Θ)) :=
    {ω | (p + t0) * n ≤ ∑ i, (if bad i ω then (1 : ℝ) else 0)} with hB3
  have hcardB : ∀ ω : (ι ⊕ ι → ℝ) × (ι → Θ),
      ((BndSet q (alphaOf ω.1) (fun i => ee (ω.2 i)) v β).card : ℝ)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_18
        = ∑ i, (if bad i ω then (1 : ℝ) else 0) := by
    intro ω
    unfold BndSet
    rw [Finset.card_filter]
    push_cast
    rfl
  have hsub : {ω : (ι ⊕ ι → ℝ) × (ι → Θ) |
      ¬ GoodEvent G q L c v h0 β (p + t0) (alphaOf ω.1) (fun i => ee (ω.2 i))}
      ⊆ (A1 ×ˢ Set.univ ∪ A2 ×ˢ Set.univ) ∪ B3 := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    apply hω
    refine ⟨not_lt.1 h1, ?_, ?_⟩
    · intro a ha
      by_contra hge
      obtain ⟨t, ht, htu⟩ := hcov a ha
      rw [htu] at hge
      exact h2 ⟨t, ht, not_lt.1 hge⟩
    · rw [hcardB ω]
      exact not_le.1 h3
  have hbadm : ∀ i, MeasurableSet {ω : (ι ⊕ ι → ℝ) × (ι → Θ) | bad i ω} := by
    intro i
    have hF : ∀ k : ℕ, Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) =>
        |Complex.arg (ee (ω.2 i) * (gammaExp q (alphaOf ω.1) v * v i) * (zeta q)⁻¹ ^ k)|) := by
      intro k
      have h1 : Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) => ee (ω.2 i)) :=
        hee.comp ((measurable_pi_apply i).comp measurable_snd)
      have h2 : Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) => gammaExp q (alphaOf ω.1) v) :=
        (measurable_gammaExp q v).comp measurable_fst
      exact (Complex.measurable_arg.comp ((h1.mul (h2.mul_const _)).mul_const _)).abs
    have : {ω : (ι ⊕ ι → ℝ) × (ι → Θ) | bad i ω}
        = ⋂ k : ℕ, {ω | Real.pi / q - β
          < |Complex.arg (ee (ω.2 i) * (gammaExp q (alphaOf ω.1) v * v i) * (zeta q)⁻¹ ^ k)|} := by
      ext ω
      simp only [bad, Set.mem_setOf_eq, Set.mem_iInter, not_exists, not_le]
    rw [this]
    exact MeasurableSet.iInter (fun k => measurableSet_lt measurable_const (hF k))
  have hB3m : MeasurableSet B3 := by
    have hsum : Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) =>
        ∑ i, (if bad i ω then (1 : ℝ) else 0)) :=
      Finset.measurable_sum _ (fun i _ =>
        Measurable.ite (hbadm i) measurable_const measurable_const)
    exact measurableSet_le measurable_const hsum
  have b1 : probB ν (A1 ×ˢ Set.univ) ≤ ENNReal.ofReal pH := by
    unfold probB
    rw [Measure.prod_prod, measure_univ, mul_one, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hSB
  have b2 : probB ν (A2 ×ˢ Set.univ) ≤ ENNReal.ofReal pU := by
    unfold probB
    rw [Measure.prod_prod, measure_univ, mul_one, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hEU
  have b3 : probB ν B3 ≤ ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) := by
    unfold probB
    refine le_trans (Measure.prod_apply_le hB3m) ?_
    have hsec : ∀ x : ι ⊕ ι → ℝ, πν (Prod.mk x ⁻¹' B3)
        ≤ ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) := by
      intro x
      let Bx : ι → Set Θ := fun i => {θ | ¬ ∃ k : ℕ,
        |Complex.arg (ee θ * (gammaExp q (alphaOf x) v * v i) * (zeta q)⁻¹ ^ k)|
          ≤ Real.pi / q - β}
      have hBxm : ∀ i, MeasurableSet (Bx i) := by
        intro i
        have : Bx i = ⋂ k : ℕ, {θ | Real.pi / q - β
            < |Complex.arg (ee θ * (gammaExp q (alphaOf x) v * v i) * (zeta q)⁻¹ ^ k)|} := by
          ext θ
          simp only [Bx, Set.mem_setOf_eq, Set.mem_iInter, not_exists, not_le]
        rw [this]
        exact MeasurableSet.iInter (fun k => measurableSet_lt measurable_const
          (Complex.measurable_arg.comp ((hee.mul_const _).mul_const _)).abs)
      have hct := count_tail (fun _ : ι => ν) Bx hBxm p t0
        (fun i => hARC (gammaExp q (alphaOf x) v * v i)) ht0
      have hseceq : Prod.mk x ⁻¹' B3 = {θ : ι → Θ | (p + t0) * (Fintype.card ι : ℝ)
          ≤ ∑ i, (Bx i).indicator (fun _ => (1 : ℝ)) (θ i)} := by
        ext θ
        simp only [Set.mem_preimage, hB3, Set.mem_setOf_eq, hn]
        have : ∀ i, (if bad i (x, θ) then (1 : ℝ) else 0)
            = (Bx i).indicator (fun _ => (1 : ℝ)) (θ i) := by
          intro i
          by_cases hb : bad i (x, θ)
          · rw [if_pos hb, Set.indicator_of_mem (show θ i ∈ Bx i from hb)]
          · rw [if_neg hb, Set.indicator_of_notMem (show θ i ∉ Bx i from hb)]
        rw [Finset.sum_congr rfl (fun i _ => this i)]
      rw [hseceq, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hct
    calc ∫⁻ x, πν (Prod.mk x ⁻¹' B3) ∂μ
        ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) ∂μ := lintegral_mono hsec
      _ = ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) := by
          rw [lintegral_const, measure_univ, mul_one]
  calc probB ν {ω | ¬ GoodEvent G q L c v h0 β (p + t0) (alphaOf ω.1) (fun i => ee (ω.2 i))}
      ≤ probB ν ((A1 ×ˢ Set.univ ∪ A2 ×ˢ Set.univ) ∪ B3) := measure_mono hsub
    _ ≤ probB ν (A1 ×ˢ Set.univ) + probB ν (A2 ×ˢ Set.univ) + probB ν B3 :=
        le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal pH + ENNReal.ofReal pU + ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) :=
        add_le_add (add_le_add b1 b2) b3
    _ = ENNReal.ofReal (pH + pU + Real.exp (-2 * n * t0 ^ 2)) := by
        rw [ENNReal.ofReal_add (add_nonneg hpH hpU) (Real.exp_pos _).le,
          ENNReal.ofReal_add hpH hpU]

open Classical in
/-- **Theorem B with the three probabilities as hypotheses**: `hSB` (small ball, `pH`),
`hEU` (the union term, `pU`, over a family covering the perturbed vectors), `hARC` (one arc,
`p`). The deterministic part is `good_of_events`. -/
theorem theoremB_gen [Nonempty ι] (hq : 3 ≤ q) {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (ee : Θ → ℂ) (hee : Measurable ee) (hee0 : ∀ θ, ee θ ≠ 0)
    {L : ℕ} {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ eps0 β h0 p t0 pH pU : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0)
    (ht0 : 0 ≤ t0) (hpH : 0 ≤ pH) (hpU : 0 ≤ pU)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (p + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20)
    (hSB : (gaussMeasure ι).real {x | ‖H q (alphaOf x) v‖ < h0} ≤ pH)
    (hARC : ∀ u : ℂ, ν.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (ee θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ p)
    {T : Type} (S : Finset T) (u : T → ι → ℂ)
    (hcov : ∀ a ∈ Pert G q L, ∃ t ∈ S, uSel G q L c v a = u t)
    (hEU : (gaussMeasure ι).real {x | ∃ t ∈ S,
      h0 * Real.sin (q * β / 2) ≤ ‖H q (alphaOf x) (u t) - H q (alphaOf x) v‖} ≤ pU) :
    probB ν {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => ee (ω.2 i))) c}
      ≤ ENNReal.ofReal (pH + pU + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) := by
  refine le_trans (measure_mono ?_)
    (prob_bound_gen G q ν ee hee L c v ht0 hpH hpU hSB S u hcov hEU hARC)
  intro ω hω hgood
  exact hω (good_of_events G q hq (fun i => hee0 _) hc hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ
    heps hβ0 hβ hh0 hcond hgood)

private theorem wm__gh_jkivilin_536f7510_18 : True := trivial

theorem sin_half_pos {q : ℕ} (hq : 3 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) :
    0 < Real.sin (q * β / 2) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqβ : (q : ℝ) * β ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_left hβ hqpos.le
    rwa [mul_div_cancel₀ _ hqpos.ne'] at this
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

open Classical in
/-- **Theorem B over edge labelings, with the small-ball probability `pH` and a per-family tail `τ`
as hypotheses.** The union runs over the `(1 + (q-1) m)^L` labelings in `EPert` (T5 d) and the arc
term is `q β / π` (T5 a). `hEU` asks for the union bound over any family of vectors within `η2`
of `v`; `EU_union_K` and `EU_union_exact` supply it. -/
theorem theoremB_tail [Nonempty ι] (hq : 3 ≤ q)
    {L : ℕ} {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ ρ' eps0 β h0 t0 η2 pH τ : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (hρ'1 : 1 ≤ ρ' * lam1) (hρ'2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ' : 0 ≤ ρ')
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0) (ht0 : 0 ≤ t0)
    (hη2 : 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (q * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20)
    (hpH : 0 ≤ pH) (hτ : 0 ≤ τ)
    (hSB : (gaussMeasure ι).real {x | ‖H q (alphaOf x) v‖ < h0} ≤ pH)
    (hEU : ∀ (S : Finset (ELab G q)) (u : ELab G q → ι → ℂ), (∀ a ∈ S, nsq (u a - v) ≤ η2) →
      (gaussMeasure ι).real {ω | ∃ a ∈ S,
        h0 * Real.sin (q * β / 2) ≤ ‖H q (alphaOf ω) (u a) - H q (alphaOf ω) v‖}
        ≤ S.card * τ) :
    probB unifAngle {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c}
      ≤ ENNReal.ofReal (pH + ((1 + G.edgeFinset.card * (q - 1)) ^ L : ℕ) * τ
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  set o := stdOrient ι with ho
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hD : 0 ≤ Delta :=
    le_trans (Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)) (hdeg i0)
  have hmu : 0 ≤ mu := le_trans (mass_nonneg ∅ v) (hflat ∅ (by simp))
  have hgap : lam2 < lam1 := by
    by_contra h
    have : lam1 - lam2 ≤ 0 := by linarith [not_lt.1 h]
    nlinarith
  have hpiq : Real.pi / q ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hq3
  have hsinb : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hn0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ (q : ℝ) * β / Real.pi := by positivity
  have Sp : Spectral (phaseAdj G q c) v lam1 lam2 Delta mu L :=
    { herm := phaseAdj_herm G q hc, unit := hv1, eig := hv, pos := hlam, gap := hgap, deg := hD,
      low := phaseAdj_low G q c Delta hdeg, top := htop, flat := hflat,
      small := small_of_condD hv1 hlam hD hmu hρ1 hρ heps
        (mul_nonneg (add_nonneg hp ht0) hn0) hsinb hcond }
  set S := EPert G q L with hS
  set u : ELab G q → ι → ℂ := fun x => uSel G q L c v (toQ G q o x) with hu
  have hcov : ∀ a ∈ Pert G q L, ∃ t ∈ S, uSel G q L c v a = u t := by
    intro a ha
    obtain ⟨_, haA, hasupp⟩ := Finset.mem_filter.1 ha
    refine ⟨ofQ G q o a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [esupp_ofQ G q o haA]; exact hasupp
    · exact uSel_edge_congr G q L c v (fun i j hadj => (toQ_ofQ_adj G q o haA hadj).symm)
  have hclose : ∀ x ∈ S, nsq (u x - v) ≤ η2 := by
    intro x hx
    have hxs : (esupp G q x).card ≤ L := (Finset.mem_filter.1 hx).2
    have hsupp : (suppQ G q (toQ G q o x)).card ≤ L := by rw [suppQ_toQ]; exact hxs
    have hI : (endsQ G q (toQ G q o x)).card ≤ 2 * L :=
      le_trans (endsQ_card G q _) (by omega)
    exact le_trans (aligned_close Sp hρ'1 hρ'2 hρ' hI
      (fun i j h => phaseAdj_agree G q c (toQ_anti G q o x) i j h)
      (Wsel_max G q L (addL q c (toQ G q o x)))) hη2
  have hcard : (S.card : ℝ) ≤ ((1 + G.edgeFinset.card * (q - 1)) ^ L : ℕ) := by
    exact_mod_cast card_EPert G q L
  have hEU' := le_trans (hEU S u hclose) (mul_le_mul_of_nonneg_right hcard hτ)
  exact theoremB_gen G q hq unifAngle eOf measurable_eOf eOf_ne_zero hc hv1 hv hlam hdeg htop hflat
    hρ1 hρ2 hρ heps hβ0 hβ hh0 ht0 hpH (by positivity) hcond hSB
    (fun u => arc_bound_q (by omega) hβ0 hβ u) S u hcov hEU'

open Classical in
/-- **Theorem B with the four sharper constants (T5).** Offsets uniform on the circle, `α` with
independent `N(0, 1/2)` real and imaginary parts, any `K ≥ 2`, and condition (D) with boundary
fraction `q β / π + t0`:
`P*(c is not L-good) ≤ h0^2
  + (1 + (q-1) m)^L · K exp(-(h0 sin(q β/2) cos(π/K))^2 / ((1+2q)^2 η2)) + exp(-2 n t0^2)`,
`m` the number of edges. Compared with `theoremB_uniform`: `h0^2` for `4 h0^2/π` (T5 b),
`(1 + (q-1) m)^L` for `(1 + 2mq)^L` (T5 d), `K exp(-s^2 cos^2(π/K)/(1+2q)^2 η2)` for
`4 exp(-s^2/(2 (1+2q)^2 η2))` (T5 c; `K = 4` is the old term), `q β/π` for `(q+1) β/π` (T5 a). -/
theorem theoremB_sharp [Nonempty ι] (hq : 3 ≤ q)
    {L : ℕ} {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ ρ' eps0 β h0 t0 η2 : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (hρ'1 : 1 ≤ ρ' * lam1) (hρ'2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ' : 0 ≤ ρ')
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0) (ht0 : 0 ≤ t0)
    (hη : 0 < η2)
    (hη2 : 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (q * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20)
    (K : ℕ) (hK : 2 ≤ K) :
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_19
    probB unifAngle {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c}
      ≤ ENNReal.ofReal (h0 ^ 2 + ((1 + G.edgeFinset.card * (q - 1)) ^ L : ℕ) *
          (K * Real.exp (-(h0 * Real.sin (q * β / 2) * Real.cos (Real.pi / K)) ^ 2
            / ((1 + 2 * (q : ℝ)) ^ 2 * η2)))
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) :=
  theoremB_tail G q hq hc hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ hρ'1 hρ'2 hρ' heps hβ0 hβ hh0
    ht0 hη2 hcond (sq_nonneg h0) (by positivity) (small_ball_H_sq q v hv1 hh0.le)
    (fun S u hcl => EU_union_K q S u v hη (mul_pos hh0 (sin_half_pos hq hβ0 hβ)) hcl K hK)

open Classical in
/-- **Theorem B with the exact Gaussian law.** As `theoremB_sharp`, with the small-ball term
`1 - exp(-h0^2)` and the per-vector tail `exp(-s^2 / |y|^2)`:
`P*(c is not L-good) ≤ (1 - exp(-h0^2))
  + (1 + (q-1) m)^L · exp(-(h0 sin(q β/2))^2 / ((1+2q)^2 η2)) + exp(-2 n t0^2)`. -/
theorem theoremB_exact [Nonempty ι] (hq : 3 ≤ q)
    {L : ℕ} {c : QLab ι q} (hc : Anti q c) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ ρ' eps0 β h0 t0 η2 : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (hρ'1 : 1 ≤ ρ' * lam1) (hρ'2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ' : 0 ≤ ρ')
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0) (ht0 : 0 ≤ t0)
    (hη : 0 < η2)
    (hη2 : 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (q * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20) :
    probB unifAngle {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c}
      ≤ ENNReal.ofReal ((1 - Real.exp (-h0 ^ 2)) + ((1 + G.edgeFinset.card * (q - 1)) ^ L : ℕ) *
          Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / ((1 + 2 * (q : ℝ)) ^ 2 * η2))
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) := by
  have hexp : Real.exp (-h0 ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg h0])
  exact theoremB_tail G q hq hc hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ hρ'1 hρ'2 hρ' heps hβ0 hβ
    hh0 ht0 hη2 hcond (by linarith) (by positivity) (small_ball_H_exact q v hv1 hh0.le).le
    (fun S u hcl => EU_union_exact q S u v hη (mul_pos hh0 (sin_half_pos hq hβ0 hβ)) hcl)

end Sharp

/-! ### Corollary B1 and the premise of Lemma 4.2 with the sharper constants -/

section CorSharp

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q]

/-- The right side of `theoremB_sharp`. -/
def boundBs (L K : ℕ) (β h0 t0 η2 : ℝ) : ℝ :=
  h0 ^ 2 + ((1 + G.edgeFinset.card * (q - 1)) ^ L : ℕ) *
    (K * Real.exp (-(h0 * Real.sin (q * β / 2) * Real.cos (Real.pi / K)) ^ 2
      / ((1 + 2 * (q : ℝ)) ^ 2 * η2)))
  + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)

private theorem wm__gh_jkivilin_536f7510_19 : True := trivial

theorem boundBs_nonneg (L K : ℕ) (β h0 t0 η2 : ℝ) : 0 ≤ boundBs G q L K β h0 t0 η2 := by
  unfold boundBs; positivity

open Classical in
/-- The hypotheses of `theoremB_sharp` for one labeling, for some choice of its parameters
(including `K ≥ 2`), with the right side at most `δ`. -/
def HypBs (L : ℕ) (δ : ℝ) (c : QLab ι q) : Prop :=
  Anti q c ∧ ∃ (v : ι → ℂ) (lam1 lam2 Delta mu ρ ρ' eps0 β h0 t0 η2 : ℝ) (K : ℕ),
    nsq v = 1 ∧ (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v ∧ 0 < lam1 ∧
    (∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta) ∧
    (∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2)) ∧
    (∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu) ∧
    1 ≤ ρ * lam1 ∧ 2 ≤ ρ * (lam1 - lam2) ∧ 0 ≤ ρ ∧
    1 ≤ ρ' * lam1 ∧ 1 ≤ ρ' * (lam1 - lam2) ∧ 0 ≤ ρ' ∧
    0 < eps0 ∧ 0 < β ∧ β ≤ Real.pi / q ∧ 0 < h0 ∧ 0 ≤ t0 ∧ 0 < η2 ∧
    2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2 ∧
    ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (q * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20 ∧
    2 ≤ K ∧ boundBs G q L K β h0 t0 η2 ≤ δ

theorem HypBs.delta_nonneg {L : ℕ} {δ : ℝ} {c : QLab ι q} (hc : HypBs G q L δ c) : 0 ≤ δ := by
  obtain ⟨hA, v, lam1, lam2, Delta, mu, ρ, ρ', eps0, β, h0, t0, η2, K, hv1, hv, hlam, hdeg, htop,
    hflat, hρ1, hρ2, hρ, hρ'1, hρ'2, hρ', heps, hβ0, hβ, hh0, ht0, hη, hη2, hcond, hK, hδ⟩ := hc
  exact le_trans (boundBs_nonneg G q L K β h0 t0 η2) hδ

theorem prob_bad_le_sharp [Nonempty ι] (hq : 3 ≤ q) {L : ℕ} {δ : ℝ} {c : QLab ι q}
    (hc : HypBs G q L δ c) :
    probB unifAngle {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c} ≤ ENNReal.ofReal δ := by
  obtain ⟨hA, v, lam1, lam2, Delta, mu, ρ, ρ', eps0, β, h0, t0, η2, K, hv1, hv, hlam, hdeg, htop,
    hflat, hρ1, hρ2, hρ, hρ'1, hρ'2, hρ', heps, hβ0, hβ, hh0, ht0, hη, hη2, hcond, hK, hδ⟩ := hc
  exact le_trans (theoremB_sharp G q hq hA hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ hρ'1 hρ'2
    hρ' heps hβ0 hβ hh0 ht0 hη hη2 hcond K hK) (ENNReal.ofReal_le_ofReal hδ)

open Classical in
/-- **Corollary B1 with the sharper constants.** -/
theorem corollaryB1_sharp [Nonempty ι] (hq : 3 ≤ q) (L : ℕ) (Ω : Finset (QLab ι q)) {δ : ℝ}
    (hΩ : ∀ c ∈ Ω, HypBs G q L δ c) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      ((Ω.filter (fun c => ¬ LGoodQ G q L
          (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c)).card : ℝ)
        ≤ δ * Ω.card := by
  rcases Ω.eq_empty_or_nonempty with hE | ⟨c0, hc0⟩
  · exact ⟨(0, 0), by simp [hE]⟩
  have hδ : 0 ≤ δ := (hΩ c0 hc0).delta_nonneg G q
  obtain ⟨ω, hω⟩ := exists_point_few_bad (probB unifAngle) Ω
    (fun c => {ω | ¬ LGoodQ G q L (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c})
    hδ (fun c hc => prob_bad_le_sharp G q hq (hΩ c hc))
  exact ⟨ω, by simpa only [Set.mem_setOf_eq] using hω⟩

variable (o : Orient ι)

open Classical in
/-- The counting step of T3 from any per-labeling bound on the probability of not being good. -/
theorem count_of_bad_bound [Nonempty ι] (L : ℕ) (Ω : Finset (ELab G q))
    {δS δF : ℝ} (hδF : 0 ≤ δF) (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hbad : ∀ x ∈ Ω, probB unifAngle {ω : (ι ⊕ ι → ℝ) × (ι → ℝ) | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) (toQ G q o x)}
        ≤ ENNReal.ofReal δF) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      (1 - δS - δF) * (q : ℝ) ^ G.edgeFinset.card
        ≤ ((univ.filter (fun x => XGood G q L
            (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) x)).card : ℝ) := by
  obtain ⟨ω, hω⟩ := exists_point_few_bad (probB unifAngle) Ω
    (fun x => {ω : (ι ⊕ ι → ℝ) × (ι → ℝ) | ¬ LGoodQ G q L
      (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) (toQ G q o x)}) hδF hbad
  refine ⟨ω, ?_⟩
  set dec := edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i)) with hdec
  set P : ELab G q → Prop := fun x => LGoodQ G q L
      (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) (toQ G q o x) with hP
  have hbad' : ((Ω.filter (fun x => ¬ P x)).card : ℝ) ≤ δF * Ω.card := by
    simpa only [Set.mem_setOf_eq] using hω
  have hsplit := Finset.card_filter_add_card_filter_not (s := Ω) P
  have hsplitR : ((Ω.filter P).card : ℝ) + ((Ω.filter (fun x => ¬ P x)).card : ℝ) = Ω.card := by
    exact_mod_cast hsplit
  have hsub : Ω.filter P ⊆ univ.filter (fun x => XGood G q L dec x) := by
    intro x hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact (XGood_iff G q o L _ _ x).2 (Finset.mem_filter.1 hx).2
  have hsubR : ((Ω.filter P).card : ℝ)
      ≤ ((univ.filter (fun x => XGood G q L dec x)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hΩle : (Ω.card : ℝ) ≤ (q : ℝ) ^ G.edgeFinset.card := by
    have h1 := Finset.card_le_univ Ω
    rw [card_ELab] at h1
    exact_mod_cast h1
  have h2 : δF * Ω.card ≤ δF * (q : ℝ) ^ G.edgeFinset.card := mul_le_mul_of_nonneg_left hΩle hδF
  nlinarith

open Classical in
/-- **The premise of Xiao's Lemma 4.2 with the sharper constants.** -/
theorem premise_lemma42_sharp [Nonempty ι] (hq : 3 ≤ q) (hG : G.Connected) (L : ℕ)
    (Ω : Finset (ELab G q)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, HypBs G q L δF (toQ G q o x)) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      XEquiv G q o (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) ∧
      (Fintype.card (ELab G q) : ℝ)
        ≤ 2 * ((univ.filter (fun x => XGood G q L
            (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) x)).card : ℝ) := by
  obtain ⟨ω, hω⟩ := count_of_bad_bound G q o L Ω hδF hcard
    (fun x hx => prob_bad_le_sharp G q hq (hΩ x hx))
  refine ⟨ω, edgeDecoder_equivariant G q o hG L _ _, ?_⟩
  rw [card_ELab]
  push_cast
  have hpos : (0 : ℝ) ≤ (q : ℝ) ^ G.edgeFinset.card := by positivity
  nlinarith

end CorSharp

/-! ### Corollary B1 and the premise of Lemma 4.2 with the exact Gaussian law -/

section CorExact

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q]

/-- The right side of `theoremB_exact`. -/
def boundBe (L : ℕ) (β h0 t0 η2 : ℝ) : ℝ :=
  (1 - Real.exp (-h0 ^ 2)) + ((1 + G.edgeFinset.card * (q - 1)) ^ L : ℕ) *
    Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / ((1 + 2 * (q : ℝ)) ^ 2 * η2))
  + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)

open Classical in
/-- The hypotheses of `theoremB_exact` for one labeling, for some choice of its parameters, with
the right side at most `δ`. -/
def HypBe (L : ℕ) (δ : ℝ) (c : QLab ι q) : Prop :=
  Anti q c ∧ ∃ (v : ι → ℂ) (lam1 lam2 Delta mu ρ ρ' eps0 β h0 t0 η2 : ℝ),
    nsq v = 1 ∧ (phaseAdj G q c).mulVec v = (lam1 : ℂ) • v ∧ 0 < lam1 ∧
    (∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta) ∧
    (∀ x : ι → ℂ, qf (phaseAdj G q c) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2)) ∧
    (∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu) ∧
    1 ≤ ρ * lam1 ∧ 2 ≤ ρ * (lam1 - lam2) ∧ 0 ≤ ρ ∧
    1 ≤ ρ' * lam1 ∧ 1 ≤ ρ' * (lam1 - lam2) ∧ 0 ≤ ρ' ∧
    0 < eps0 ∧ 0 < β ∧ β ≤ Real.pi / q ∧ 0 < h0 ∧ 0 ≤ t0 ∧ 0 < η2 ∧
    2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2 ∧
    ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (q * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20 ∧
    boundBe G q L β h0 t0 η2 ≤ δ

theorem HypBe.delta_nonneg {L : ℕ} {δ : ℝ} {c : QLab ι q} (hc : HypBe G q L δ c) : 0 ≤ δ := by
  obtain ⟨hA, v, lam1, lam2, Delta, mu, ρ, ρ', eps0, β, h0, t0, η2, hv1, hv, hlam, hdeg, htop,
    hflat, hρ1, hρ2, hρ, hρ'1, hρ'2, hρ', heps, hβ0, hβ, hh0, ht0, hη, hη2, hcond, hδ⟩ := hc
  have hexp : Real.exp (-h0 ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg h0])
  refine le_trans ?_ hδ
  unfold boundBe
  have : 0 ≤ 1 - Real.exp (-h0 ^ 2) := by linarith
  positivity

theorem prob_bad_le_exact [Nonempty ι] (hq : 3 ≤ q) {L : ℕ} {δ : ℝ} {c : QLab ι q}
    (hc : HypBe G q L δ c) :
    probB unifAngle {ω | ¬ LGoodQ G q L
        (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c} ≤ ENNReal.ofReal δ := by
  obtain ⟨hA, v, lam1, lam2, Delta, mu, ρ, ρ', eps0, β, h0, t0, η2, hv1, hv, hlam, hdeg, htop,
    hflat, hρ1, hρ2, hρ, hρ'1, hρ'2, hρ', heps, hβ0, hβ, hh0, ht0, hη, hη2, hcond, hδ⟩ := hc
  exact le_trans (theoremB_exact G q hq hA hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ hρ'1 hρ'2
    hρ' heps hβ0 hβ hh0 ht0 hη hη2 hcond) (ENNReal.ofReal_le_ofReal hδ)

open Classical in
/-- **Corollary B1 with the exact Gaussian law.** -/
theorem corollaryB1_exact [Nonempty ι] (hq : 3 ≤ q) (L : ℕ) (Ω : Finset (QLab ι q)) {δ : ℝ}
    (hΩ : ∀ c ∈ Ω, HypBe G q L δ c) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
      ((Ω.filter (fun c => ¬ LGoodQ G q L
          (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c)).card : ℝ)
        ≤ δ * Ω.card := by
  rcases Ω.eq_empty_or_nonempty with hE | ⟨c0, hc0⟩
  · exact ⟨(0, 0), by simp [hE]⟩
  have hδ : 0 ≤ δ := (hΩ c0 hc0).delta_nonneg G q
  obtain ⟨ω, hω⟩ := exists_point_few_bad (probB unifAngle) Ω
    (fun c => {ω | ¬ LGoodQ G q L (phaseDecoder G q L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c})
    hδ (fun c hc => prob_bad_le_exact G q hq (hΩ c hc))
  exact ⟨ω, by simpa only [Set.mem_setOf_eq] using hω⟩

variable (o : Orient ι)

open Classical in
/-- **The premise of Xiao's Lemma 4.2 with the exact Gaussian law.** -/
theorem premise_lemma42_exact [Nonempty ι] (hq : 3 ≤ q) (hG : G.Connected) (L : ℕ)
    (Ω : Finset (ELab G q)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, HypBe G q L δF (toQ G q o x)) :
    ∃ ω : (ι ⊕ ι → ℝ) × (ι → ℝ),
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_20
      XEquiv G q o (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) ∧
      (Fintype.card (ELab G q) : ℝ)
        ≤ 2 * ((univ.filter (fun x => XGood G q L
            (edgeDecoder G q o L (alphaOf ω.1) (fun i => eOf (ω.2 i))) x)).card : ℝ) := by
  obtain ⟨ω, hω⟩ := count_of_bad_bound G q o L Ω hδF hcard
    (fun x hx => prob_bad_le_exact G q hq (hΩ x hx))
  refine ⟨ω, edgeDecoder_equivariant G q o hG L _ _, ?_⟩
  rw [card_ELab]
  push_cast
  have hpos : (0 : ℝ) ≤ (q : ℝ) ^ G.edgeFinset.card := by positivity
  nlinarith

end CorExact

end SP361

end

#print axioms SP361.exists_point_few_bad
#print axioms SP361.prob_bad_le
#print axioms SP361.corollaryB1
#print axioms SP361.corollaryB1_common
#print axioms SP361.card_ELab
#print axioms SP361.suppQ_toQ
#print axioms SP361.esupp_ofQ
#print axioms SP361.phaseDecoder_edge_congr
#print axioms SP361.LGoodQ_edge_congr
#print axioms SP361.edgeDecoder_equivariant
#print axioms SP361.XGood_iff
#print axioms SP361.corollaryB1_count
#print axioms SP361.premise_lemma42
#print axioms SP361.arc_bound_q
#print axioms SP361.exists_rot
#print axioms SP361.complex_tail_K
#print axioms SP361.disc_law
#print axioms SP361.small_ball_sq
#print axioms SP361.small_ball_H_sq
#print axioms SP361.card_EPert
#print axioms SP361.EU_union_K
#print axioms SP361.prob_bound_gen
#print axioms SP361.theoremB_gen
#print axioms SP361.theoremB_tail
#print axioms SP361.theoremB_sharp
#print axioms SP361.theoremB_exact
#print axioms SP361.prob_bad_le_sharp
#print axioms SP361.corollaryB1_sharp
#print axioms SP361.count_of_bad_bound
#print axioms SP361.premise_lemma42_sharp
#print axioms SP361.gauss2_disc
#print axioms SP361.small_ball_exact
#print axioms SP361.small_ball_H_exact
#print axioms SP361.complex_tail_exact
#print axioms SP361.EU_union_exact
#print axioms SP361.prob_bad_le_exact
#print axioms SP361.corollaryB1_exact
#print axioms SP361.premise_lemma42_exact

-- ===== END OF VERBATIM COPY OF 361 TheoremBCor.lean =====

/-!
# SP362 T8 (q ≥ 3): Tseitin local evaluation from the 361 premise

Everything above the marker line is a verbatim copy of side-project361_workdir/lean/TheoremBCor.lean
(sha256 16a73dea5361da4c7f10ead220762c743944dc8e093a640f92d74a33d4c1b2c9), unchanged. Below the
marker: a copy of side-project362_workdir/lean/Lemma42.lean without its import line and without
its `#print axioms` block (source sha256 9c771e978ac55c4adabb6668dc432d2142db2daa4c4d25433ae2a989ec5db1de), then the bridge `SP362B`.
-/

/-!
# SP362: Xiao's Lemma 4.2 (arXiv 2612.22450 v1) on an arbitrary finite simple graph

Standalone file (Mathlib only). `Orient`, `ELab`, `esupp`, `cob`, `XEquiv`, `XGood` restate the
definitions of side-project361 `TheoremBCor.lean` with identical content.

Paper map (NOTES.md quotes the text):
* `nu`: a minimum-support representative of a potential, chosen once per class (Section 4.2).
* `Omega`: the quotient `(Z/q)^E / im B^T`; the space is `V = Omega → K` with basis `vb`.
* `Xop`: the shift (4.3); `Tsh`: the Fourier projections (4.6).
* `Psi`: transfer map from the group algebra `K[(Z/q)^E]` to `V` at a good labeling `c`; it
  carries out the bookkeeping behind (4.4) and the "usual cyclic character identities".
* `LocalEval`: Definition 3.1; `tseitin`: the CNF `F_{b,q}` of Section 2.1 on a general graph.
* Main theorem: `lemma42`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

private theorem wm__gh_jkivilin_536f7510_20 : True := trivial

noncomputable section

namespace SP362

/-! ## T1. The setting -/

/-- An orientation of the pairs of `ι` (as in 361): for distinct `i, j` exactly one of `r i j`,
`r j i` holds; the edge `{i, j}` runs from `i` (tail) to `j` (head) when `r i j`. -/
structure Orient (ι : Type) where
  r : ι → ι → Prop
  dec : DecidableRel r
  tourn : ∀ i j, i ≠ j → (r i j ↔ ¬ r j i)

attribute [instance] Orient.dec

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Setting

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q] (o : Orient ι)

/-- Edge labelings `(Z/q)^E`. -/
abbrev ELab := G.edgeSet → ZMod q

/-- The support of an edge labeling. -/
def esupp (a : ELab G q) : Finset G.edgeSet := univ.filter (fun e => a e ≠ 0)

/-- `g_tail - g_head` on an unordered pair, read along the orientation. -/
def cobVal (g : ι → ZMod q) : Sym2 ι → ZMod q :=
  Sym2.lift ⟨fun i j => if o.r i j then g i - g j else g j - g i, by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases h : o.r i j
      · have h' : ¬ o.r j i := (o.tourn i j hij).1 h
        simp [h, h']
      · have h' : o.r j i := by
          by_contra h'; exact h ((o.tourn i j hij).2 h')
        simp [h, h']⟩

theorem cobVal_mk (g : ι → ZMod q) (i j : ι) :
    cobVal q o g s(i, j) = if o.r i j then g i - g j else g j - g i := rfl

/-- The coboundary `B^T g` (`g_tail - g_head` on each edge). -/
def cob (g : ι → ZMod q) : ELab G q := fun e => cobVal q o g e.1

/-- Xiao's (4.1): `s(x + B^T g) = s(x) + g` up to a constant. -/
def XEquiv (s : ELab G q → ι → ZMod q) : Prop :=
  ∀ (x : ELab G q) (g : ι → ZMod q), ∃ t : ZMod q, ∀ i, s (x + cob G q o g) i = s x i + g i + t

/-- Xiao's (4.2): for every `a` supported on at most `L` edges, `s(x + a) - s(x)` agrees with a
constant outside at most `n/20` vertices. -/
def XGood (L : ℕ) (s : ELab G q → ι → ZMod q) (x : ELab G q) : Prop :=
  ∀ a : ELab G q, (esupp G q a).card ≤ L → ∃ t : ZMod q,
    ((univ.filter (fun i => s (x + a) i - s x i ≠ t)).card : ℝ) ≤ (Fintype.card ι : ℝ) / 20

theorem cob_add (g g' : ι → ZMod q) : cob G q o (g + g') = cob G q o g + cob G q o g' := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ i j =>
    show cobVal q o (g + g') s(i, j) = cobVal q o g s(i, j) + cobVal q o g' s(i, j)
    simp only [cobVal_mk, Pi.add_apply]
    split_ifs <;> ring

theorem cob_zero : cob G q o 0 = 0 := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ i j =>
    show cobVal q o 0 s(i, j) = 0
    simp only [cobVal_mk, Pi.zero_apply]
    split_ifs <;> ring

/-- `B^T` as an additive map. -/
def cobHom : (ι → ZMod q) →+ ELab G q where
  toFun := cob G q o
  map_zero' := cob_zero G q o
  map_add' := cob_add G q o

/-- `im B^T`. -/
def cobRange : AddSubgroup (ELab G q) := (cobHom G q o).range

theorem cob_mem (g : ι → ZMod q) : cob G q o g ∈ cobRange G q o := ⟨g, rfl⟩

/-- The edges at a vertex. -/
def incE (v : ι) : Finset G.edgeSet := univ.filter (fun e => v ∈ (e : Sym2 ι))

/-- `B_{v,e}` for all `e`: the row `v` of the incidence matrix, `= (B^T 1_v)_e`. -/
def Bv (v : ι) : ELab G q := cob G q o (Pi.single v 1)

theorem Bv_off {v : ι} {e : G.edgeSet} (he : e ∉ incE G v) : Bv G q o v e = 0 := by
  obtain ⟨e, hE⟩ := e
  have hv : v ∉ e := by simpa [incE] using he
  clear he
  revert hE hv
  induction e using Sym2.ind with
  | _ i j =>
    intro hE hv
    have hi : i ≠ v := fun h => hv (h ▸ Sym2.mem_mk_left i j)
    have hj : j ≠ v := fun h => hv (h ▸ Sym2.mem_mk_right i j)
    show cobVal q o (Pi.single v 1) s(i, j) = 0
    simp [cobVal_mk, Pi.single_apply, hi, hj]

theorem esupp_Bv (v : ι) : esupp G q (Bv G q o v) ⊆ incE G v := by
  intro e he
  by_contra h
  exact (mem_filter.1 he).2 (Bv_off G q o h)

/-- The unit array at edge `e`. -/
def unitE (e : G.edgeSet) : ELab G q := Pi.single e 1

theorem esupp_add (a b : ELab G q) : esupp G q (a + b) ⊆ esupp G q a ∪ esupp G q b := by
  intro e he
  simp only [esupp, mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at he ⊢
  by_contra h
  push Not at h
  exact he (by rw [h.1, h.2, add_zero])

theorem esupp_nsmul_unitE (n : ℕ) (e : G.edgeSet) : esupp G q (n • unitE G q e) ⊆ {e} := by
  intro e' he'
  rw [esupp, mem_filter] at he'
  rw [mem_singleton]
  by_contra h
  exact he'.2 (by rw [Pi.smul_apply, unitE, Pi.single_eq_of_ne h, smul_zero])

theorem esupp_zero : esupp G q 0 = ∅ := by
  ext e; simp [esupp]

end Setting

/-! ## T2. Potentials and minimum-support representatives -/

section Potentials

variable (q : ℕ) [NeZero q]

/-- Support of a vertex function. -/
def vsupp (g : ι → ZMod q) : Finset ι := univ.filter (fun i => g i ≠ 0)

/-- The constant function. -/
def cst (k : ZMod q) : ι → ZMod q := fun _ => k

/-- All representatives of the potential `[g]`. -/
def cands (g : ι → ZMod q) : Finset (ι → ZMod q) := univ.image (fun k : ZMod q => g + cst q k)

/-- A minimum-support element of a finite set of functions; it depends only on the set. -/
def minRep (S : Finset (ι → ZMod q)) : ι → ZMod q :=
  if h : S.Nonempty then Classical.choose (S.exists_min_image (fun f => (vsupp q f).card) h)
  else 0

/-- Xiao's `ν`: a minimum-support representative of `[g]`, the same for the whole class. -/
def nu (g : ι → ZMod q) : ι → ZMod q := minRep q (cands q g)

theorem cands_nonempty (g : ι → ZMod q) : (cands q g).Nonempty :=
  ⟨g + cst q 0, mem_image_of_mem _ (mem_univ 0)⟩

theorem minRep_spec {S : Finset (ι → ZMod q)} (h : S.Nonempty) :
    minRep q S ∈ S ∧ ∀ f ∈ S, (vsupp q (minRep q S)).card ≤ (vsupp q f).card := by
  simp only [minRep, h, ↓reduceDIte]; exact Classical.choose_spec (S.exists_min_image _ h)

theorem nu_rep (g : ι → ZMod q) : ∃ k, nu q g = g + cst q k := by
  obtain ⟨hm, -⟩ := minRep_spec q (cands_nonempty q g)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_21
  obtain ⟨k, -, hk⟩ := mem_image.1 hm
  exact ⟨k, hk.symm⟩

private theorem wm__gh_jkivilin_536f7510_21 : True := trivial

theorem nu_min (g : ι → ZMod q) (k : ZMod q) :
    (vsupp q (nu q g)).card ≤ (vsupp q (g + cst q k)).card :=
  (minRep_spec q (cands_nonempty q g)).2 _ (mem_image_of_mem _ (mem_univ k))

theorem cands_add_cst (g : ι → ZMod q) (k : ZMod q) : cands q (g + cst q k) = cands q g := by
  ext f
  simp only [cands, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨k + j, by funext i; simp [cst, add_assoc]⟩
  · rintro ⟨j, rfl⟩; exact ⟨j - k, by funext i; simp [cst]⟩

theorem nu_add_cst (g : ι → ZMod q) (k : ZMod q) : nu q (g + cst q k) = nu q g := by
  unfold nu; rw [cands_add_cst]

theorem cst_zero : cst (ι := ι) q 0 = 0 := rfl

theorem vsupp_add_cst_neg (g : ι → ZMod q) (t : ZMod q) :
    vsupp q (g + cst q (-t)) = univ.filter (fun i => g i ≠ t) := by
  ext i
  rw [vsupp, mem_filter, mem_filter]
  simp only [mem_univ, true_and, Pi.add_apply, cst]
  rw [← sub_eq_add_neg, sub_ne_zero]

theorem vsupp_eq_empty {g : ι → ZMod q} (h : vsupp q g = ∅) : g = 0 := by
  funext i
  by_contra hi
  have : i ∈ vsupp q g := by rw [vsupp, mem_filter]; exact ⟨mem_univ _, by simpa using hi⟩
  rw [h] at this; simp at this

theorem nu_zero : nu q (0 : ι → ZMod q) = 0 := by
  apply vsupp_eq_empty
  have h := nu_min q (0 : ι → ZMod q) 0
  rw [cst_zero, add_zero] at h
  have h0 : vsupp q (0 : ι → ZMod q) = ∅ := by ext i; simp [vsupp]
  rw [h0, card_empty, Nat.le_zero, card_eq_zero] at h
  exact h

theorem vsupp_sub (f g : ι → ZMod q) : vsupp q (f - g) ⊆ vsupp q f ∪ vsupp q g := by
  intro i hi
  simp only [vsupp, mem_filter, mem_univ, true_and, mem_union, Pi.sub_apply] at hi ⊢
  by_contra h; push Not at h
  exact hi (by rw [h.1, h.2, sub_zero])

theorem vsupp_add (f g : ι → ZMod q) : vsupp q (f + g) ⊆ vsupp q f ∪ vsupp q g := by
  intro i hi
  simp only [vsupp, mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
  by_contra h; push Not at h
  exact hi (by rw [h.1, h.2, add_zero])

theorem vsupp_single (v : ι) : vsupp q (Pi.single v (1 : ZMod q)) ⊆ {v} := by
  intro i hi
  simp only [vsupp, mem_filter, mem_univ, true_and] at hi
  rw [mem_singleton]
  by_contra h
  exact hi (Pi.single_eq_of_ne h _)

/-- "Two representatives of support less than n/2 agree at some vertex and differ by a constant,
so they coincide": in the form used, two representatives whose supports add up to less than `n`
coincide. -/
theorem eq_of_small {f g : ι → ZMod q} {k : ZMod q} (hfg : f = g + cst q k)
    (hs : (vsupp q f).card + (vsupp q g).card < Fintype.card ι) : f = g := by
  by_cases hk : k = 0
  · subst hk; rw [hfg, cst_zero, add_zero]
  · exfalso
    have hcover : (univ : Finset ι) ⊆ vsupp q f ∪ vsupp q g := by
      intro i _
      by_contra hi
      simp only [vsupp, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hi
      apply hk
      have := congrFun hfg i
      simp only [Pi.add_apply, cst] at this
      rw [hi.1, hi.2, zero_add] at this
      exact this.symm
    have h1 := card_le_card hcover
    have h2 := card_union_le (vsupp q f) (vsupp q g)
    rw [card_univ] at h1
    omega

/-- The pairing `β · g`. -/
def dot (β g : ι → ZMod q) : ZMod q := ∑ i, β i * g i

theorem dot_add (β f g : ι → ZMod q) : dot q β (f + g) = dot q β f + dot q β g := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_sub (β f g : ι → ZMod q) : dot q β (f - g) = dot q β f - dot q β g := by
  simp [dot, mul_sub, sum_sub_distrib]

theorem dot_single (β : ι → ZMod q) (v : ι) : dot q β (Pi.single v 1) = β v := by
  simp [dot, Pi.single_apply]

theorem dot_zero (β : ι → ZMod q) : dot q β 0 = 0 := by simp [dot]

end Potentials

/-! ## The key lemmas at a good labeling (the support counts behind (4.4) and (4.5)) -/

section Key

variable {G : SimpleGraph ι} [DecidableRel G.Adj] {q : ℕ} [NeZero q] {o : Orient ι}
variable {s : ELab G q → ι → ZMod q} {L : ℕ}

/-- `d_c(a) = ν(s(c + a) - s(c))`. -/
def dd (s : ELab G q → ι → ZMod q) (c a : ELab G q) : ι → ZMod q := nu q (s (c + a) - s c)

theorem dd_zero (c : ELab G q) : dd s c 0 = 0 := by
  unfold dd; rw [add_zero, sub_self, nu_zero]

/-- At a good `c`, `‖d_c(a)‖₀ ≤ n/20` for `|supp a| ≤ L`. -/
theorem dd_small {c a : ELab G q} (hc : XGood G q L s c) (ha : (esupp G q a).card ≤ L) :
    ((vsupp q (dd s c a)).card : ℝ) ≤ (Fintype.card ι : ℝ) / 20 := by
  obtain ⟨t, ht⟩ := hc a ha
  have h1 := nu_min q (s (c + a) - s c) (-t)
  rw [vsupp_add_cst_neg] at h1
  have h2 : ((vsupp q (dd s c a)).card : ℝ)
      ≤ ((univ.filter (fun i => (s (c + a) - s c) i ≠ t)).card : ℝ) := by exact_mod_cast h1
  simpa only [Pi.sub_apply] using h2.trans ht

/-- The telescoping identity behind (4.4): at a good `c`, for `a, a'` supported on at most `L`
edges, `ν(s(c + a') - s(c + a)) = d_c(a') - d_c(a)`. Only `n > 0` is used. -/
theorem nu_diff (hn : 0 < Fintype.card ι) {c a a' : ELab G q} (hc : XGood G q L s c)
    (ha : (esupp G q a).card ≤ L) (ha' : (esupp G q a').card ≤ L) :
    nu q (s (c + a') - s (c + a)) = dd s c a' - dd s c a := by
  set h := dd s c a' - dd s c a with hh
  obtain ⟨k1, hk1⟩ := nu_rep q (s (c + a') - s c)
  obtain ⟨k2, hk2⟩ := nu_rep q (s (c + a) - s c)
  have hX : s (c + a') - s (c + a) = h + cst q (k2 - k1) := by
    rw [hh]; unfold dd; rw [hk1, hk2]; funext i; simp [cst]; ring
  rw [hX, nu_add_cst]
  obtain ⟨k3, hk3⟩ := nu_rep q h
  apply eq_of_small q hk3
  have hmin := nu_min q h 0
  rw [cst_zero, add_zero] at hmin
  have hsub : ((vsupp q h).card : ℝ) ≤ (vsupp q (dd s c a')).card + (vsupp q (dd s c a)).card := by
    have := (card_le_card (vsupp_sub q (dd s c a') (dd s c a))).trans
      (card_union_le _ _)
    exact_mod_cast this
  have h1 := dd_small hc ha
  have h2 := dd_small hc ha'
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have : ((vsupp q (nu q h)).card : ℝ) + (vsupp q h).card < Fintype.card ι := by
    have : ((vsupp q (nu q h)).card : ℝ) ≤ (vsupp q h).card := by exact_mod_cast hmin
    linarith
  exact_mod_cast this

/-- The vertex identity behind (4.5): at a good `c`, if `a` and `a + B^T 1_v` are supported on at
most `L` edges, `d_c(a + B^T 1_v) = d_c(a) + 1_v`. Uses `n ≥ 2`. -/
theorem dd_vertex (hn : 2 ≤ Fintype.card ι) (hs : XEquiv G q o s) {c a : ELab G q}
    (hc : XGood G q L s c) (v : ι) (ha : (esupp G q a).card ≤ L)
    (hab : (esupp G q (a + Bv G q o v)).card ≤ L) :
    dd s c (a + Bv G q o v) = dd s c a + Pi.single v 1 := by
  obtain ⟨t, ht⟩ := hs (c + a) (Pi.single v 1)
  obtain ⟨k, hk⟩ := nu_rep q (s (c + a) - s c)
  set Y := s (c + a) - s c + Pi.single v 1 with hY
  have h1 : dd s c (a + Bv G q o v) = nu q Y := by
    unfold dd
    have : s (c + (a + Bv G q o v)) - s c = Y + cst q t := by
      rw [← add_assoc]; unfold Bv
      funext i; rw [Pi.sub_apply, ht i]; simp [hY, cst]; ring
    rw [this, nu_add_cst]
  obtain ⟨k', hk'⟩ := nu_rep q Y
  rw [h1]
  have h2 : dd s c a + Pi.single v 1 = Y + cst q k := by
    unfold dd; rw [hk, hY]; funext i; simp [cst]; ring
  apply eq_of_small q (k := k' - k)
  · rw [hk', h2]; funext i; simp [cst]
  · have hA := dd_small hc hab
    rw [h1] at hA
    have hB := dd_small hc ha
    have hC : ((vsupp q (dd s c a + Pi.single v 1)).card : ℝ) ≤ (vsupp q (dd s c a)).card + 1 := by
      have := (card_le_card (vsupp_add q (dd s c a) (Pi.single v 1))).trans
        (card_union_le _ _)
      have h1' := card_le_card (vsupp_single q v)
      rw [card_singleton] at h1'
      have : (vsupp q (dd s c a + Pi.single v 1)).card ≤ (vsupp q (dd s c a)).card + 1 := by
        omega
      exact_mod_cast this
    have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    have : ((vsupp q (nu q Y)).card : ℝ) + (vsupp q (dd s c a + Pi.single v 1)).card
        < Fintype.card ι := by linarith
    exact_mod_cast this

/-- Goodness is invariant under `c ↦ c + B^T g` (by (4.1)). -/
theorem good_shift (hs : XEquiv G q o s) {c : ELab G q} (hc : XGood G q L s c)
    (g : ι → ZMod q) : XGood G q L s (c + cob G q o g) := by
  intro a ha
  obtain ⟨t, ht⟩ := hc a ha
  obtain ⟨t1, ht1⟩ := hs (c + a) g
  obtain ⟨t2, ht2⟩ := hs c g
  refine ⟨t + (t1 - t2), ?_⟩
  have : univ.filter (fun i => s (c + cob G q o g + a) i - s (c + cob G q o g) i ≠ t + (t1 - t2))
      = univ.filter (fun i => s (c + a) i - s c i ≠ t) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [show c + cob G q o g + a = c + a + cob G q o g by abel, ht1 i, ht2 i]
    constructor
    · intro h h'; apply h; rw [← h']; ring
    · intro h h'; apply h; linear_combination h'
  rw [this]; exact ht

theorem good_shift_iff (hs : XEquiv G q o s) (c : ELab G q) (g : ι → ZMod q) :
    XGood G q L s (c + cob G q o g) ↔ XGood G q L s c := by
  constructor
  · intro h
    have := good_shift hs h (-g)
    rwa [add_assoc, ← cob_add, add_neg_cancel, cob_zero, add_zero] at this
  · intro h; exact good_shift hs h g

end Key

/-! ## Roots of unity; the Fourier projections in any `K`-algebra -/

section Roots

variable (q : ℕ) [NeZero q]

theorem pow_mod_q {R : Type} [Monoid R] {x : R} (hx : x ^ q = 1) (n : ℕ) :
    x ^ n = x ^ (n % q) := by
  conv_lhs => rw [← Nat.div_add_mod n q, pow_add, pow_mul, hx, one_pow, one_mul]

theorem pow_val_natCast {R : Type} [Monoid R] {x : R} (hx : x ^ q = 1) (n : ℕ) :
    x ^ ((n : ZMod q).val) = x ^ n := by
  rw [ZMod.val_natCast, ← pow_mod_q q hx]

theorem pow_val_add {R : Type} [Monoid R] {x : R} (hx : x ^ q = 1) (a b : ZMod q) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [← pow_add, ← pow_val_natCast q hx (a.val + b.val)]
  congr 2
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem pow_val_mul {R : Type} [Monoid R] {x : R} (hx : x ^ q = 1) (a b : ZMod q) :
    x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [← pow_mul, ← pow_val_natCast q hx (a.val * b.val)]
  congr 2
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

variable {K : Type} [Field K]

/-- `ω^k` for `k ∈ Z/q`, with `k` represented in `{0, …, q-1}`. -/
def ep (ω : K) (k : ZMod q) : K := ω ^ k.val

variable {q} {ω : K}

theorem ep_zero : ep q ω 0 = 1 := by simp [ep]

theorem ep_add (hω : IsPrimitiveRoot ω q) (a b : ZMod q) :
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_22
    ep q ω (a + b) = ep q ω a * ep q ω b := pow_val_add q hω.pow_eq_one a b

private theorem wm__gh_jkivilin_536f7510_22 : True := trivial

theorem ep_mul (hω : IsPrimitiveRoot ω q) (a b : ZMod q) :
    ep q ω (a * b) = ep q ω a ^ b.val := pow_val_mul q hω.pow_eq_one a b

theorem ep_ne_zero (hω : IsPrimitiveRoot ω q) (a : ZMod q) : ep q ω a ≠ 0 :=
  pow_ne_zero _ (hω.ne_zero (NeZero.ne q))

theorem ep_ne_one (hω : IsPrimitiveRoot ω q) {k : ZMod q} (hk : k ≠ 0) : ep q ω k ≠ 1 := by
  intro h
  rw [ep, hω.pow_eq_one_iff_dvd] at h
  exact hk ((ZMod.val_eq_zero k).1 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt k)))

theorem ep_inj (hω : IsPrimitiveRoot ω q) {a b : ZMod q} (h : ep q ω a = ep q ω b) : a = b := by
  by_contra hab
  apply ep_ne_one hω (sub_ne_zero.2 hab)
  have h2 := ep_add hω (a - b) b
  rw [sub_add_cancel, h] at h2
  exact mul_right_cancel₀ (ep_ne_zero hω b) (h2.symm.trans (one_mul _).symm)

theorem ep_sum (hω : IsPrimitiveRoot ω q) {α : Type} (S : Finset α) (f : α → ZMod q) :
    ∏ x ∈ S, ep q ω (f x) = ep q ω (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ep_zero]
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, ih, ep_add hω]

/-- The character sum: `∑_j ω^(k j) = q [k = 0]`. -/
theorem char_sum (hω : IsPrimitiveRoot ω q) (k : ZMod q) :
    ∑ j : ZMod q, ep q ω (k * j) = if k = 0 then (q : K) else 0 := by
  split_ifs with hk
  · subst hk; simp [ep_zero, ZMod.card]
  · set S := ∑ j : ZMod q, ep q ω (k * j) with hS
    have h1 : S = S * ep q ω k := by
      conv_lhs => rw [hS, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod q))]
      rw [hS, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [Equiv.coe_addRight, mul_add, mul_one, ep_add hω]
    have h2 : S * (ep q ω k - 1) = 0 := by rw [mul_sub, mul_one, ← h1, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) (ep_ne_one hω hk)

variable {R : Type} [Ring R] [Algebra K R]

variable (q ω) in
/-- The Fourier projection (4.6), `q⁻¹ ∑_j ω^(-a j) x^j`, in any `K`-algebra. -/
def tt (x : R) (a : ZMod q) : R := (q : K)⁻¹ • ∑ j : ZMod q, ep q ω (-(a * j)) • x ^ j.val

theorem x_mul_tt (hω : IsPrimitiveRoot ω q) {x : R} (hx : x ^ q = 1) (a : ZMod q) :
    x * tt q ω x a = ep q ω a • tt q ω x a := by
  unfold tt
  rw [mul_smul_comm, smul_comm (ep q ω a) ((q : K)⁻¹)]
  congr 1
  rw [mul_sum, smul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod q))
    (fun j => ep q ω a • ep q ω (-(a * j)) • x ^ j.val)]
  apply sum_congr rfl
  intro j _
  simp only [Equiv.coe_addRight]
  rw [mul_smul_comm, ← pow_succ', smul_smul, ← ep_add hω]
  have h1 : x ^ (j + 1).val = x ^ (j.val + 1) := by
    rw [← pow_val_natCast q hx (j.val + 1)]
    congr 2; push_cast; rw [ZMod.natCast_zmod_val]
  rw [h1, show a + -(a * (j + 1)) = -(a * j) by ring]

theorem xpow_mul_tt (hω : IsPrimitiveRoot ω q) {x : R} (hx : x ^ q = 1) (a : ZMod q) (n : ℕ) :
    x ^ n * tt q ω x a = ep q ω a ^ n • tt q ω x a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, x_mul_tt hω hx, smul_smul, pow_succ, mul_comm]

/-- Orthogonality of the projections for one edge. -/
theorem tt_mul_tt (hω : IsPrimitiveRoot ω q) {x : R} (hx : x ^ q = 1) (a b : ZMod q) :
    tt q ω x b * tt q ω x a = if a = b then tt q ω x a else 0 := by
  have hq : (q : K) ≠ 0 := (hω.neZero').out
  have h1 : tt q ω x b * tt q ω x a
      = ((q : K)⁻¹ * ∑ j : ZMod q, ep q ω ((a - b) * j)) • tt q ω x a := by
    conv_lhs => rw [tt]
    rw [smul_mul_assoc, sum_mul]
    simp_rw [smul_mul_assoc, xpow_mul_tt hω hx, smul_smul]
    rw [← sum_smul, smul_smul]
    congr 2
    apply sum_congr rfl
    intro j _
    rw [← ep_mul hω, ← ep_add hω]
    congr 1; ring
  rw [h1, char_sum hω]
  split_ifs with h1' h2' h3'
  · rw [inv_mul_cancel₀ hq, one_smul]
  · exact absurd (sub_eq_zero.1 h1') h2'
  · exact absurd (sub_eq_zero.2 h3') h1'
  · rw [mul_zero, zero_smul]

theorem tt_idem (hω : IsPrimitiveRoot ω q) {x : R} (hx : x ^ q = 1) (a : ZMod q) :
    tt q ω x a * tt q ω x a = tt q ω x a := by
  rw [tt_mul_tt hω hx]; simp

/-- The projections for one edge sum to the identity. -/
theorem sum_tt (hω : IsPrimitiveRoot ω q) (x : R) : ∑ a : ZMod q, tt q ω x a = 1 := by
  have hq : (q : K) ≠ 0 := (hω.neZero').out
  unfold tt
  rw [← smul_sum, sum_comm]
  simp_rw [← sum_smul]
  have h : ∀ j : ZMod q, ∑ a : ZMod q, ep q ω (-(a * j)) = if j = 0 then (q : K) else 0 := by
    intro j
    have := char_sum hω (-j)
    simp only [neg_eq_zero] at this
    rw [← this]
    apply sum_congr rfl; intro a _; congr 1; ring
  simp_rw [h]
  simp only [ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, ZMod.val_zero, pow_zero]
  rw [smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- For pairwise orthogonal elements, `∏ (1 - p a) = 1 - ∑ p a`. -/
theorem prod_one_sub {R : Type} [CommRing R] {α : Type} [DecidableEq α] (p : α → R)
    (hp : ∀ a b, a ≠ b → p a * p b = 0) (S : Finset α) :
    ∏ a ∈ S, (1 - p a) = 1 - ∑ a ∈ S, p a := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    rw [prod_insert hb, sum_insert hb, ih]
    have : p b * ∑ a ∈ S, p a = 0 := by
      rw [mul_sum]
      exact sum_eq_zero (fun a ha => hp b a (fun h => hb (h ▸ ha)))
    linear_combination this

/-- For commuting idempotents the product along a word is the product over its set of letters. -/
theorem list_prod_idem {R : Type} [CommMonoid R] {α : Type} [DecidableEq α] (f : α → R)
    (hf : ∀ i, f i * f i = f i) (w : List α) : (w.map f).prod = ∏ i ∈ w.toFinset, f i := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.toFinset_cons]
    by_cases h : i ∈ w.toFinset
    · rw [insert_eq_of_mem h, ← mul_prod_erase _ _ h, ← mul_assoc, hf]
    · rw [prod_insert h]

end Roots

/-! ## Definition 3.1: local evaluations of a CNF -/

section Def31

/-- A clause: a finite set of literals `(x, true) = x`, `(x, false) = ¬x`. -/
abbrev Clause (Var : Type) := Finset (Var × Bool)

variable (K : Type) [Field K] {Var : Type}

/-- The violation polynomial: `∏ (1 - x)` over positive literals times `∏ x` over negative ones. -/
def fC (C : Clause Var) : MvPolynomial Var K :=
  ∏ l ∈ C, (if l.2 then 1 - MvPolynomial.X l.1 else MvPolynomial.X l.1)

variable {K} {V : Type} [AddCommGroup V] [Module K V]

/-- `T_{i_1} ⋯ T_{i_s}` for the word `[i_1, …, i_s]` (the last letter acts first). -/
def wordOp (T : Var → Module.End K V) (w : List Var) : Module.End K V := (w.map T).prod

/-- A polynomial evaluated at `T`, with the factors of each monomial in the order `ord`. -/
def polyOp (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V) (f : MvPolynomial Var K) :
    Module.End K V :=
  ∑ m ∈ f.support, f.coeff m • wordOp T (ord m)

/-- One fixed order for the factors of each monomial. -/
def canonOrd (m : Var →₀ ℕ) : List Var := m.toMultiset.toList

/-- **Definition 3.1.** A local evaluation through degree `D` of the CNF `F` on `V`: maps `T i`,
a subspace `U`; (1) for `u ∈ U`, `T_{i_s} ⋯ T_{i_1} u` with `s ≤ D` depends only on the set
`{i_1, …, i_s}`; (2) every clause has `deg f_C ≤ D` and `f_C(T) u = 0` on `U`. -/
structure LocalEval (K V : Type) [Field K] [AddCommGroup V] [Module K V] {Var : Type}
    [DecidableEq Var] (F : Set (Clause Var)) (D : ℕ) where
  T : Var → Module.End K V
  U : Submodule K V
  setDep : ∀ u ∈ U, ∀ w w' : List Var, w.length ≤ D → w'.length ≤ D →
    w.toFinset = w'.toFinset → wordOp T w u = wordOp T w' u
  deg : ∀ C ∈ F, (fC K C).totalDegree ≤ D
  kill : ∀ C ∈ F, ∀ u ∈ U, polyOp canonOrd T (fC K C) u = 0

theorem length_canonOrd (m : Var →₀ ℕ) : (canonOrd m).length = m.sum (fun _ e => e) := by
  unfold canonOrd
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

/-- The remark after Definition 3.1: on `U`, every order of the factors gives the same value
through degree `D`. -/
theorem polyOp_order_indep [DecidableEq Var] {F : Set (Clause Var)} {D : ℕ}
    (E : LocalEval K V F D) (ord : (Var →₀ ℕ) → List Var)
    (hord : ∀ m, ((ord m : List Var) : Multiset Var) = m.toMultiset)
    {f : MvPolynomial Var K} (hf : f.totalDegree ≤ D) {u : V} (hu : u ∈ E.U) :
    polyOp ord E.T f u = polyOp canonOrd E.T f u := by
  unfold polyOp
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  apply sum_congr rfl
  intro m hm
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  congr 1
  have hdeg := MvPolynomial.le_totalDegree hm
  apply E.setDep u hu
  · rw [← Multiset.coe_card, hord, Finsupp.card_toMultiset]; exact hdeg.trans hf
  · rw [length_canonOrd]; exact hdeg.trans hf
  · unfold canonOrd
    rw [List.toFinset, List.toFinset, hord, Multiset.coe_toList]

end Def31

/-! ## The Tseitin formula `F_{b,q}` of Section 2.1, on a general graph -/

section Tseitin

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q] (o : Orient ι)

/-- The variables `x_{e,a}`. -/
abbrev TVar := G.edgeSet × ZMod q

/-- Edge clause `⋁_a x_{e,a}`. -/
def edgePos (e : G.edgeSet) : Clause (TVar G q) := univ.image (fun a : ZMod q => ((e, a), true))

/-- Edge clause `¬x_{e,a} ∨ ¬x_{e,a'}`. -/
def edgePair (e : G.edgeSet) (a a' : ZMod q) : Clause (TVar G q) :=
  {((e, a), false), ((e, a'), false)}

/-- Vertex clause `⋁_{e ∋ v} ¬x_{e,y_e}` for the tuple `(y_e)_{e ∋ v}`. -/
def vertexCl (v : ι) (y : ELab G q) : Clause (TVar G q) :=
  (incE G v).image (fun e => ((e, y e), false))

/-- The Tseitin CNF with charge `β`: for each edge `e`, `⋁_a x_{e,a}` and all `¬x_{e,a} ∨ ¬x_{e,a'}`
with `a ≠ a'`; for each vertex `v` and each tuple `(y_e)_{e ∋ v}` with
`∑_{e ∋ v} B_{v,e} y_e ≠ β_v`, the clause `⋁_{e ∋ v} ¬x_{e,y_e}`. -/
def tseitin (β : ι → ZMod q) : Set (Clause (TVar G q)) :=
  {C | (∃ e, C = edgePos G q e) ∨ (∃ e a a', a ≠ a' ∧ C = edgePair G q e a a') ∨
    (∃ v, ∃ y : ELab G q, ∑ e ∈ incE G v, Bv G q o v e * y e ≠ β v ∧ C = vertexCl G q v y)}

end Tseitin

/-! ## Small algebra facts -/

section Misc

theorem multiset_map_prod {α R : Type} [CommMonoid R] (m : α →₀ ℕ) (f : α → R) :
    (m.toMultiset.map f).prod = ∏ i ∈ m.support, f i ^ m i := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

theorem prod_smul_eq {K A α : Type} [Field K] [CommRing A] [Algebra K A] (S : Finset α)
    (c : α → K) (P : α → A) : ∏ x ∈ S, c x • P x = (∏ x ∈ S, c x) • ∏ x ∈ S, P x := by
  simp_rw [Algebra.smul_def]
  rw [prod_mul_distrib, map_prod]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_23

private theorem wm__gh_jkivilin_536f7510_23 : True := trivial

theorem aeval_fC {K Var A : Type} [Field K] [CommRing A] [Algebra K A] (C : Clause Var)
    (F : Var → A) :
    MvPolynomial.aeval F (fC K C) = ∏ l ∈ C, (if l.2 then 1 - F l.1 else F l.1) := by
  unfold fC
  rw [map_prod]
  apply prod_congr rfl
  intro l _
  split_ifs <;> simp

theorem totalDegree_fC {K Var : Type} [Field K] (C : Clause Var) :
    (fC K C).totalDegree ≤ C.card := by
  unfold fC
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  rw [card_eq_sum_ones]
  apply sum_le_sum
  intro l _
  split_ifs
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_X]
    simp
  · rw [MvPolynomial.totalDegree_X]

end Misc

/-! ## T3–T6. The construction of Section 4.2 -/

section Construction

open Classical

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q] (o : Orient ι)

/-- The index set `Ω = (Z/q)^E / im B^T` of the basis of `V`. -/
abbrev Omega := ELab G q ⧸ cobRange G q o

/-- The class `[c] ∈ Ω`. -/
abbrev cls (c : ELab G q) : Omega G q o := QuotientAddGroup.mk c

/-- The basis vector `v[w]` of `V = Ω → K`. -/
def vb (K : Type) [Field K] (w : Omega G q o) : Omega G q o → K := Pi.single w 1

/-- The group algebra `K[(Z/q)^E]`, used to track products of shifts at a good labeling. -/
abbrev GA (K : Type) [Field K] := AddMonoidAlgebra K (ELab G q)

/-- The generator `[unit e]` of the group algebra. -/
def xg (K : Type) [Field K] (e : G.edgeSet) : GA G q K := AddMonoidAlgebra.single (unitE G q e) 1

/-- Elements of the group algebra supported on labelings supported in `S`. -/
def MS (K : Type) [Field K] (S : Finset G.edgeSet) : Submodule K (GA G q K) :=
  Submodule.span K {P | ∃ a : ELab G q, esupp G q a ⊆ S ∧ P = AddMonoidAlgebra.single a 1}

variable {K : Type} [Field K] (β : ι → ZMod q) (s : ELab G q → ι → ZMod q) (ω : K)

/-- The scalar of (4.3) at a class, computed at its chosen representative. -/
def phi (e : G.edgeSet) (w : Omega G q o) : K :=
  ep q ω (dot q β (nu q (s (Quotient.out w + unitE G q e) - s (Quotient.out w))))

/-- The shift (4.3): `X_e v[c] = ω^(β·ν(s(c+e) - s(c))) v[c+e]`. -/
def Xop (e : G.edgeSet) : Module.End K (Omega G q o → K) where
  toFun f w := phi G q o β s ω e (w - cls G q o (unitE G q e)) * f (w - cls G q o (unitE G q e))
  map_add' f g := by funext w; simp only [Pi.add_apply]; ring
  map_smul' r f := by funext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The Fourier projections (4.6), `T_{e,a} = q⁻¹ ∑_j ω^(-a j) X_e^j`, for the variable
`x_{e,a}`. -/
def Tsh (i : TVar G q) : Module.End K (Omega G q o → K) := tt q ω (Xop G q o β s ω i.1) i.2

/-- Their counterparts in the group algebra. -/
def tA (i : TVar G q) : GA G q K := tt q ω (xg G q K i.1) i.2

/-- The transfer map at `c`: `[a] ↦ ω^(β·d_c(a)) v[c + a]`. -/
def Psi (c : ELab G q) : GA G q K →ₗ[K] (Omega G q o → K) :=
  (Finsupp.linearCombination K (fun a : ELab G q =>
      ep q ω (dot q β (dd s c a)) • vb G q o K (cls G q o (c + a)))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- `U`: the span of the good classes. -/
def Usp (K : Type) [Field K] (L : ℕ) : Submodule K (Omega G q o → K) :=
  Submodule.span K (Set.range (fun w : {w : Omega G q o // XGood G q L s (Quotient.out w)} =>
    vb G q o K w.1))

variable {G q o β s ω}

theorem cls_add (a b : ELab G q) : cls G q o (a + b) = cls G q o a + cls G q o b :=
  QuotientAddGroup.mk_add _ a b

theorem cls_add_cob (c : ELab G q) (g : ι → ZMod q) :
    cls G q o (c + cob G q o g) = cls G q o c :=
  QuotientAddGroup.mk_add_of_mem c (cob_mem G q o g)

theorem out_cls (c : ELab G q) : ∃ g, Quotient.out (cls G q o c) = c + cob G q o g := by
  obtain ⟨h, hh⟩ := QuotientAddGroup.mk_out_eq_add (cobRange G q o) c
  obtain ⟨g, hg⟩ := AddMonoidHom.mem_range.1 h.2
  exact ⟨g, by rw [hh, ← hg]; rfl⟩

theorem good_out_iff (hs : XEquiv G q o s) (L : ℕ) (c : ELab G q) :
    XGood G q L s (Quotient.out (cls G q o c)) ↔ XGood G q L s c := by
  obtain ⟨g, hg⟩ := out_cls (o := o) c
  rw [hg]; exact good_shift_iff hs c g

theorem phi_cls (hs : XEquiv G q o s) (c : ELab G q) (e : G.edgeSet) :
    phi G q o β s ω e (cls G q o c) = ep q ω (dot q β (nu q (s (c + unitE G q e) - s c))) := by
  obtain ⟨g, hg⟩ := out_cls (o := o) c
  unfold phi
  rw [hg]
  obtain ⟨t1, ht1⟩ := hs (c + unitE G q e) g
  obtain ⟨t2, ht2⟩ := hs c g
  have : s (c + cob G q o g + unitE G q e) - s (c + cob G q o g)
      = (s (c + unitE G q e) - s c) + cst q (t1 - t2) := by
    funext i
    rw [show c + cob G q o g + unitE G q e = c + unitE G q e + cob G q o g by abel]
    simp only [Pi.sub_apply, Pi.add_apply, ht1 i, ht2 i, cst]
    ring
  rw [this, nu_add_cst]

theorem Xop_vb (hs : XEquiv G q o s) (c : ELab G q) (e : G.edgeSet) :
    Xop G q o β s ω e (vb G q o K (cls G q o c))
      = ep q ω (dot q β (nu q (s (c + unitE G q e) - s c))) • vb G q o K (cls G q o (c + unitE G q e)) := by
  rw [← phi_cls hs c e]
  funext w
  simp only [Xop, LinearMap.coe_mk, AddHom.coe_mk, vb, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply]
  by_cases h : w = cls G q o (c + unitE G q e)
  · have h' : w - cls G q o (unitE G q e) = cls G q o c := by
      rw [h, cls_add, add_sub_cancel_right]
    rw [if_pos h', if_pos h, h']
  · have h' : w - cls G q o (unitE G q e) ≠ cls G q o c := by
      intro h'; apply h; rw [← sub_add_cancel w (cls G q o (unitE G q e)), h', cls_add]
    rw [if_neg h', if_neg h, mul_zero, mul_zero]

theorem Psi_single (c a : ELab G q) (r : K) :
    Psi G q o β s ω c (AddMonoidAlgebra.single a r)
      = r • (ep q ω (dot q β (dd s c a)) • vb G q o K (cls G q o (c + a))) := by
  simp [Psi, Finsupp.linearCombination_single]

theorem Psi_one (c : ELab G q) : Psi G q o β s ω c 1 = vb G q o K (cls G q o c) := by
  rw [AddMonoidAlgebra.one_def, Psi_single, dd_zero, dot_zero, ep_zero, one_smul, one_smul,
    add_zero]

theorem single_mem_MS {S : Finset G.edgeSet} {a : ELab G q} (ha : esupp G q a ⊆ S) (r : K) :
    AddMonoidAlgebra.single a r ∈ MS G q K S := by
  have : AddMonoidAlgebra.single a r = r • AddMonoidAlgebra.single a (1 : K) := by
    rw [AddMonoidAlgebra.smul_single', mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

theorem mul_mem_MS {S : Finset G.edgeSet} {P Q : GA G q K} (hP : P ∈ MS G q K S)
    (hQ : Q ∈ MS G q K S) : P * Q ∈ MS G q K S := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction hQ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      exact single_mem_MS ((esupp_add G q a b).trans (union_subset ha hb)) 1
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

theorem one_mem_MS (S : Finset G.edgeSet) : (1 : GA G q K) ∈ MS G q K S := by
  rw [AddMonoidAlgebra.one_def]
  exact single_mem_MS (by rw [esupp_zero]; exact empty_subset _) 1

theorem xg_pow_mem_MS {S : Finset G.edgeSet} {e : G.edgeSet} (he : e ∈ S) (n : ℕ) :
    xg G q K e ^ n ∈ MS G q K S := by
  rw [xg, AddMonoidAlgebra.single_pow, one_pow]
  exact single_mem_MS ((esupp_nsmul_unitE G q n e).trans (singleton_subset_iff.2 he)) 1

theorem xg_pow_q (e : G.edgeSet) : xg G q K e ^ q = 1 := by
  rw [xg, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.one_def]
  congr 1
  funext e'
  simp [unitE, Pi.single_apply]

theorem tA_mem_MS {S : Finset G.edgeSet} {i : TVar G q} (hi : i.1 ∈ S) :
    tA G q ω i ∈ MS G q K S := by
  unfold tA tt
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (xg_pow_mem_MS hi _)))

theorem esupp_unitE (e : G.edgeSet) : esupp G q (unitE G q e) ⊆ {e} := by
  simpa using esupp_nsmul_unitE G q 1 e

theorem tA_idem (hω : IsPrimitiveRoot ω q) (i : TVar G q) :
    tA G q ω i * tA G q ω i = tA G q ω i :=
  tt_idem hω (xg_pow_q i.1) i.2

theorem tA_orth (hω : IsPrimitiveRoot ω q) (e : G.edgeSet) {a b : ZMod q} (hab : a ≠ b) :
    tA G q ω (e, a) * tA G q ω (e, b) = 0 := by
  have h := tt_mul_tt hω (xg_pow_q (K := K) e) b a
  rw [if_neg (Ne.symm hab)] at h
  exact h

theorem sum_tA (hω : IsPrimitiveRoot ω q) (e : G.edgeSet) :
    ∑ a : ZMod q, tA G q ω (e, a) = 1 :=
  sum_tt hω (xg G q K e)

/-- **(4.4), one step.** At a good `c`, on elements supported in a set `S` of at most `L` edges
containing `e`, the shift `X_e` acts through multiplication by `[e]`. -/
theorem Xop_Psi (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {S : Finset G.edgeSet} (hS : S.card ≤ L)
    {e : G.edgeSet} (he : e ∈ S) {P : GA G q K} (hP : P ∈ MS G q K S) :
    Xop G q o β s ω e (Psi G q o β s ω c P) = Psi G q o β s ω c (xg G q K e * P) := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have hau : esupp G q (a + unitE G q e) ⊆ S :=
      (esupp_add G q _ _).trans (union_subset ha ((esupp_unitE e).trans
        (singleton_subset_iff.2 he)))
    have key := nu_diff hn hc ((card_le_card ha).trans hS) ((card_le_card hau).trans hS)
    rw [xg, AddMonoidAlgebra.single_mul_single, one_mul, Psi_single, Psi_single, one_smul,
      one_smul, map_smul, Xop_vb hs, smul_smul,
      show c + a + unitE G q e = c + (a + unitE G q e) by abel, key, dot_sub, ← ep_add hω,
      add_sub_cancel, add_comm (unitE G q e) a]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add, map_add]
  | smul r x _ hx => rw [map_smul, map_smul, hx, mul_smul_comm, map_smul]

theorem Xpow_Psi (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {S : Finset G.edgeSet} (hS : S.card ≤ L)
    {e : G.edgeSet} (he : e ∈ S) {P : GA G q K} (hP : P ∈ MS G q K S) (n : ℕ) :
    (Xop G q o β s ω e ^ n) (Psi G q o β s ω c P) = Psi G q o β s ω c (xg G q K e ^ n * P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih,
      Xop_Psi hn hω hs hc hS he (mul_mem_MS (xg_pow_mem_MS he n) hP), ← mul_assoc, ← pow_succ']

/-- **(4.6) transferred.** `T_{e,a}` acts through multiplication by its counterpart. -/
theorem Tsh_Psi (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {S : Finset G.edgeSet} (hS : S.card ≤ L)
    {i : TVar G q} (hi : i.1 ∈ S) {P : GA G q K} (hP : P ∈ MS G q K S) :
    Tsh G q o β s ω i (Psi G q o β s ω c P) = Psi G q o β s ω c (tA G q ω i * P) := by
  unfold Tsh tA tt
  rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_mul_assoc, sum_mul, map_smul, map_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply, Xpow_Psi hn hω hs hc hS hi hP, smul_mul_assoc, map_smul]

/-- **(4.4) for words.** A word of projections on letters with edges in `S` acts on `Ψ_c P`
through the product of the counterparts. -/
theorem word_Psi (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {S : Finset G.edgeSet} (hS : S.card ≤ L)
    (w : List (TVar G q)) (hw : ∀ i ∈ w, i.1 ∈ S) {P : GA G q K} (hP : P ∈ MS G q K S) :
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_24
    wordOp (Tsh G q o β s ω) w (Psi G q o β s ω c P)
        = Psi G q o β s ω c ((w.map (tA G q ω)).prod * P) ∧
      (w.map (tA G q ω)).prod * P ∈ MS G q K S := by
  induction w with
  | nil => simp only [wordOp, List.map_nil, List.prod_nil, one_mul]; exact ⟨rfl, hP⟩
  | cons i w ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    have hi := hw i List.mem_cons_self
    refine ⟨?_, ?_⟩
    · show ((Tsh G q o β s ω i) * wordOp (Tsh G q o β s ω) w) (Psi G q o β s ω c P) = _
      rw [Module.End.mul_apply, h1, Tsh_Psi hn hω hs hc hS hi h2, List.map_cons, List.prod_cons,
        mul_assoc]
    · rw [List.map_cons, List.prod_cons, mul_assoc]
      exact mul_mem_MS (tA_mem_MS hi) h2

/-- On a good basis vector, a word of length at most `L` gives `Ψ_c` of the product of the
counterparts over the SET of its letters. -/
theorem word_vb (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) (w : List (TVar G q)) (hw : w.length ≤ L) :
    wordOp (Tsh G q o β s ω) w (vb G q o K (cls G q o c))
      = Psi G q o β s ω c (∏ i ∈ w.toFinset, tA G q ω i) := by
  have hS : (w.toFinset.image Prod.fst).card ≤ L :=
    (card_image_le.trans (List.toFinset_card_le w)).trans hw
  have hw' : ∀ i ∈ w, i.1 ∈ w.toFinset.image Prod.fst :=
    fun i hi => mem_image_of_mem _ (List.mem_toFinset.2 hi)
  rw [← Psi_one (β := β) (s := s) (ω := ω), (word_Psi hn hω hs hc hS w hw' (one_mem_MS _)).1,
    mul_one, list_prod_idem (tA G q ω) (tA_idem hω) w]

/-- A polynomial of degree at most `L`, evaluated in any order, on a good basis vector. -/
theorem polyOp_vb (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {f : MvPolynomial (TVar G q) K}
    (hf : f.totalDegree ≤ L) (ord : (TVar G q →₀ ℕ) → List (TVar G q))
    (hord : ∀ m, ((ord m : List (TVar G q)) : Multiset (TVar G q)) = m.toMultiset) :
    polyOp ord (Tsh G q o β s ω) f (vb G q o K (cls G q o c))
      = Psi G q o β s ω c (MvPolynomial.aeval (tA G q ω) f) := by
  unfold polyOp
  rw [LinearMap.sum_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
  apply sum_congr rfl
  intro m hm
  rw [LinearMap.smul_apply, ← Algebra.smul_def, map_smul]
  congr 1
  have hlen : (ord m).length ≤ L := by
    rw [← Multiset.coe_card, hord, Finsupp.card_toMultiset]
    exact (MvPolynomial.le_totalDegree hm).trans hf
  have hS : ((ord m).toFinset.image Prod.fst).card ≤ L :=
    (card_image_le.trans (List.toFinset_card_le _)).trans hlen
  have hw' : ∀ i ∈ ord m, i.1 ∈ (ord m).toFinset.image Prod.fst :=
    fun i hi => mem_image_of_mem _ (List.mem_toFinset.2 hi)
  rw [← Psi_one (β := β) (s := s) (ω := ω),
    (word_Psi hn hω hs hc hS (ord m) hw' (one_mem_MS _)).1, mul_one]
  congr 1
  rw [← Multiset.prod_coe, ← Multiset.map_coe, hord, multiset_map_prod]

/-- The vertex step behind (4.5): at a good `c`, multiplication by `[B^T 1_v]` becomes the scalar
`ω^(β_v)` on elements supported on the edges at `v`. -/
theorem Psi_Bv (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) (v : ι) (hL : (incE G v).card ≤ L)
    {P : GA G q K} (hP : P ∈ MS G q K (incE G v)) :
    Psi G q o β s ω c (AddMonoidAlgebra.single (Bv G q o v) 1 * P)
      = ep q ω (β v) • Psi G q o β s ω c P := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have hab : esupp G q (a + Bv G q o v) ⊆ incE G v :=
      (esupp_add G q _ _).trans (union_subset ha (esupp_Bv G q o v))
    have h1 := dd_vertex hn hs hc v ((card_le_card ha).trans hL) ((card_le_card hab).trans hL)
    rw [AddMonoidAlgebra.single_mul_single, one_mul, Psi_single, Psi_single, one_smul, one_smul,
      add_comm (Bv G q o v) a, h1, dot_add, dot_single, ep_add hω,
      show c + (a + Bv G q o v) = (c + a) + cob G q o (Pi.single v 1) by rw [Bv, add_assoc],
      cls_add_cob, smul_smul, mul_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [mul_smul_comm, map_smul, map_smul, hx, smul_comm]

private theorem wm__gh_jkivilin_536f7510_24 : True := trivial

theorem single_Bv (v : ι) :
    AddMonoidAlgebra.single (Bv G q o v) (1 : K)
      = ∏ e ∈ incE G v, xg G q K e ^ (Bv G q o v e).val := by
  simp_rw [xg, AddMonoidAlgebra.single_pow, one_pow]
  rw [AddMonoidAlgebra.prod_single, prod_const_one]
  congr 1
  funext e'
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, unitE, Pi.single_apply, smul_ite, smul_zero, nsmul_eq_mul, mul_one]
  rw [sum_ite_eq]
  split_ifs with h
  · exact (ZMod.natCast_zmod_val _).symm
  · exact Bv_off G q o h

/-- The character identity at a vertex: `[B^T 1_v] ∏_e t_{e,y_e} = ω^(∑ B_{v,e} y_e) ∏_e t_{e,y_e}`. -/
theorem vertex_char (hω : IsPrimitiveRoot ω q) (v : ι) (y : ELab G q) :
    AddMonoidAlgebra.single (Bv G q o v) (1 : K) * ∏ e ∈ incE G v, tA G q ω (e, y e)
      = ep q ω (∑ e ∈ incE G v, Bv G q o v e * y e) • ∏ e ∈ incE G v, tA G q ω (e, y e) := by
  rw [single_Bv, ← prod_mul_distrib]
  have : ∀ e ∈ incE G v, xg G q K e ^ (Bv G q o v e).val * tA G q ω (e, y e)
      = ep q ω (Bv G q o v e * y e) • tA G q ω (e, y e) := by
    intro e _
    rw [tA, xpow_mul_tt hω (xg_pow_q e), ← ep_mul hω, mul_comm]
  rw [prod_congr rfl this, prod_smul_eq, ep_sum hω]

/-- **(4.5) applied to a forbidden tuple**: the vertex-clause violation vanishes on `v[c]`. -/
theorem Psi_vertex_zero (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q)
    (hs : XEquiv G q o s) {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) (v : ι)
    (hL : (incE G v).card ≤ L) (y : ELab G q)
    (hy : ∑ e ∈ incE G v, Bv G q o v e * y e ≠ β v) :
    Psi G q o β s ω c (∏ e ∈ incE G v, tA G q ω (e, y e)) = 0 := by
  have hP : (∏ e ∈ incE G v, tA G q ω (e, y e)) ∈ MS G q K (incE G v) :=
    prod_induction _ (· ∈ MS G q K (incE G v)) (fun _ _ ha hb => mul_mem_MS ha hb)
      (one_mem_MS _) (fun e he => tA_mem_MS he)
  have h1 := Psi_Bv (β := β) hn hω hs hc v hL hP
  rw [vertex_char hω, map_smul] at h1
  have h2 : (ep q ω (∑ e ∈ incE G v, Bv G q o v e * y e) - ep q ω (β v)) •
      Psi G q o β s ω c (∏ e ∈ incE G v, tA G q ω (e, y e)) = 0 := by
    rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · exact absurd (ep_inj hω (sub_eq_zero.1 h)) hy
  · exact h

theorem card_incE (v : ι) : (incE G v).card = G.degree v := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  apply card_bij (fun e _ => e.1)
  · intro e he
    have hv : v ∈ (e : Sym2 ι) := (mem_filter.1 he).2
    rw [SimpleGraph.incidenceFinset, Set.mem_toFinset]
    exact ⟨e.2, hv⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro e he
    rw [SimpleGraph.incidenceFinset, Set.mem_toFinset] at he
    exact ⟨⟨e, he.1⟩, mem_filter.2 ⟨mem_univ _, he.2⟩, rfl⟩

theorem card_clause_le {β : ι → ZMod q} {D : ℕ} (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    {C : Clause (TVar G q)} (hC : C ∈ tseitin G q o β) : C.card ≤ D := by
  rcases hC with ⟨e, rfl⟩ | ⟨e, a, a', hne, rfl⟩ | ⟨v, y, -, rfl⟩
  · refine card_image_le.trans ?_
    rw [card_univ, ZMod.card]; exact hqD
  · have h2 : 2 ≤ q := by
      have : ({a, a'} : Finset (ZMod q)).card ≤ Fintype.card (ZMod q) := card_le_univ _
      rw [card_pair hne, ZMod.card] at this; exact this
    refine (card_insert_le _ _).trans ?_
    rw [card_singleton]; omega
  · refine card_image_le.trans ?_
    rw [card_incE]; exact hdeg v

/-- Property 2 of Definition 3.1 on a good basis vector. -/
theorem kill_vb (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L D : ℕ} (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D) {c : ELab G q}
    (hc : XGood G q L s c) {C : Clause (TVar G q)} (hC : C ∈ tseitin G q o β) :
    polyOp canonOrd (Tsh G q o β s ω) (fC K C) (vb G q o K (cls G q o c)) = 0 := by
  have hn0 : 0 < Fintype.card ι := by omega
  have hdC : (fC K C).totalDegree ≤ L :=
    ((totalDegree_fC C).trans (card_clause_le hqD hdeg hC)).trans hDL
  rw [polyOp_vb hn0 hω hs hc hdC canonOrd (fun m => Multiset.coe_toList _), aeval_fC]
  rcases hC with ⟨e, rfl⟩ | ⟨e, a, a', hne, rfl⟩ | ⟨v, y, hy, rfl⟩
  · rw [edgePos, prod_image (fun a _ b _ h => by simpa using h)]
    simp only [ite_true]
    rw [prod_one_sub (fun a => tA G q ω (e, a)) (fun a b hab => tA_orth hω e hab) univ,
      sum_tA hω, sub_self, map_zero]
  · rw [edgePair, prod_pair (by simpa using hne)]
    simp only [Bool.false_eq_true, ite_false]
    rw [tA_orth hω e hne, map_zero]
  · rw [vertexCl, prod_image (fun a _ b _ h => by simp at h; exact h.1)]
    simp only [Bool.false_eq_true, ite_false]
    exact Psi_vertex_zero hn hω hs hc v ((le_of_eq (card_incE v)).trans
      ((hdeg v).trans hDL)) y hy

/-- **Property 1 of Definition 3.1.** -/
theorem setDep_U (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L D : ℕ} (hDL : D ≤ L) :
    ∀ u ∈ Usp G q o s K L, ∀ w w' : List (TVar G q), w.length ≤ D → w'.length ≤ D →
      w.toFinset = w'.toFinset →
      wordOp (Tsh G q o β s ω) w u = wordOp (Tsh G q o β s ω) w' u := by
  intro u hu w w' hw hw' hww
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w0, hw0⟩, rfl⟩ := hx
    have hc : cls G q o (Quotient.out w0) = w0 := QuotientAddGroup.out_eq' w0
    show wordOp _ w (vb G q o K w0) = wordOp _ w' (vb G q o K w0)
    rw [← hc, word_vb hn hω hs hw0 w (hw.trans hDL), word_vb hn hω hs hw0 w' (hw'.trans hDL), hww]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, hx]

/-- **Property 2 of Definition 3.1.** -/
theorem kill_U (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L D : ℕ} (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D) :
    ∀ C ∈ tseitin G q o β, ∀ u ∈ Usp G q o s K L,
      polyOp canonOrd (Tsh G q o β s ω) (fC K C) u = 0 := by
  intro C hC u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w0, hw0⟩, rfl⟩ := hx
    have hc : cls G q o (Quotient.out w0) = w0 := QuotientAddGroup.out_eq' w0
    show polyOp _ _ _ (vb G q o K w0) = 0
    rw [← hc]
    exact kill_vb hn hω hs hDL hqD hdeg hw0 hC
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-! ### The operator statements (4.4), (4.5), (4.6) in the paper's form -/

/-- Products of powers of shifts along a list of (edge, exponent) pairs, transferred. -/
theorem Xlist_Psi (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {S : Finset G.edgeSet} (hS : S.card ≤ L)
    (l : List (G.edgeSet × ℕ)) (hl : ∀ p ∈ l, p.1 ∈ S) {P : GA G q K} (hP : P ∈ MS G q K S) :
    (l.map (fun p => Xop G q o β s ω p.1 ^ p.2)).prod (Psi G q o β s ω c P)
        = Psi G q o β s ω c ((l.map (fun p => xg G q K p.1 ^ p.2)).prod * P) ∧
      (l.map (fun p => xg G q K p.1 ^ p.2)).prod * P ∈ MS G q K S := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, one_mul]; exact ⟨rfl, hP⟩
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    have hp := hl p List.mem_cons_self
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, Module.End.mul_apply, h1,
        Xpow_Psi hn hω hs hc hS hp h2, List.map_cons, List.prod_cons, mul_assoc]
    · rw [List.map_cons, List.prod_cons, mul_assoc]
      exact mul_mem_MS (xg_pow_mem_MS hp _) h2

theorem xg_list_prod (es : List G.edgeSet) :
    (es.map (fun e => xg G q K e ^ 1)).prod
      = AddMonoidAlgebra.single (es.map (unitE G q)).sum (1 : K) := by
  induction es with
  | nil => simp [AddMonoidAlgebra.one_def]
  | cons e es ih =>
    rw [List.map_cons, List.prod_cons, ih, pow_one, xg, AddMonoidAlgebra.single_mul_single,
      one_mul, List.map_cons, List.sum_cons]

/-- **(4.4).** At a good `c`, a sequence of unit shifts using at most `L` distinct edges
(repetitions allowed) maps `v[c]` to `ω^(β·d_c(a)) v[c + a]`, `a` the sum of the unit arrays. -/
theorem eq44 (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) (es : List G.edgeSet)
    (hes : es.toFinset.card ≤ L) :
    (es.map (Xop G q o β s ω)).prod (vb G q o K (cls G q o c))
      = ep q ω (dot q β (dd s c (es.map (unitE G q)).sum))
          • vb G q o K (cls G q o (c + (es.map (unitE G q)).sum)) := by
  have h := (Xlist_Psi (β := β) hn hω hs hc hes (es.map (fun e => (e, 1)))
    (fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact List.mem_toFinset.2 he) (one_mem_MS _)).1
  simp only [List.map_map, Function.comp_def, pow_one, mul_one] at h
  rw [← Psi_one (β := β) (s := s) (ω := ω), h]
  have h2 := xg_list_prod (K := K) (G := G) (q := q) es
  simp only [pow_one] at h2
  rw [h2, Psi_single, one_smul]

/-- (4.4), consequences: such products can be reordered on `v[c]`. -/
theorem eq44_perm (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) {es es' : List G.edgeSet} (hp : es.Perm es')
    (hes : es.toFinset.card ≤ L) :
    (es.map (Xop G q o β s ω)).prod (vb G q o K (cls G q o c))
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_25
      = (es'.map (Xop G q o β s ω)).prod (vb G q o K (cls G q o c)) := by
  have hes' : es'.toFinset.card ≤ L := by rw [← List.toFinset_eq_of_perm _ _ hp]; exact hes
  rw [eq44 hn hω hs hc es hes, eq44 hn hω hs hc es' hes', (hp.map (unitE G q)).sum_eq]

/-- (4.4), consequences: `X_e^q` acts as the identity on `v[c]` (here `L ≥ 1`). -/
theorem eq44_pow_q (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (hL : 1 ≤ L) {c : ELab G q} (hc : XGood G q L s c) (e : G.edgeSet) :
    (Xop G q o β s ω e ^ q) (vb G q o K (cls G q o c)) = vb G q o K (cls G q o c) := by
  have hrep : (List.replicate q e).toFinset.card ≤ L := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact absurd h (NeZero.ne q)
    · rw [List.toFinset_replicate_of_ne_zero (by omega), card_singleton]; exact hL
  have h := eq44 (β := β) hn hω hs hc (List.replicate q e) hrep
  rw [List.map_replicate, List.prod_replicate, List.map_replicate, List.sum_replicate] at h
  have hz : q • unitE G q e = 0 := by
    funext e'; simp [unitE, Pi.single_apply]
  rw [h, hz, dd_zero, dot_zero, ep_zero, one_smul, add_zero]

/-- To check an identity of linear maps on `U`, it suffices to check it on good basis vectors. -/
theorem U_ext {L : ℕ} {A B : Module.End K (Omega G q o → K)}
    (h : ∀ c, XGood G q L s c → A (vb G q o K (cls G q o c)) = B (vb G q o K (cls G q o c))) :
    ∀ u ∈ Usp G q o s K L, A u = B u := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨w0, hw0⟩, rfl⟩ := hx
    have hc : cls G q o (Quotient.out w0) = w0 := QuotientAddGroup.out_eq' w0
    show A (vb G q o K w0) = B (vb G q o K w0)
    rw [← hc]; exact h _ hw0
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, hx]

/-- **(4.5).** For a vertex of degree at most `L`, `∏_{e ∋ v} X_e^(B_{v,e}) = ω^(β_v)` on `U`
(exponents represented in `{0, …, q-1}`; the product in the order of `(incE v).toList`). -/
theorem eq45 (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (v : ι) (hv : G.degree v ≤ L) :
    ∀ u ∈ Usp G q o s K L,
      (((incE G v).toList.map (fun e => (e, (Bv G q o v e).val))).map
        (fun p => Xop G q o β s ω p.1 ^ p.2)).prod u = ep q ω (β v) • u := by
  have hL : (incE G v).card ≤ L := (le_of_eq (card_incE v)).trans hv
  have hn0 : 0 < Fintype.card ι := by omega
  apply U_ext (B := ep q ω (β v) • (1 : Module.End K (Omega G q o → K)))
  intro c hc
  have h := (Xlist_Psi (β := β) hn0 hω hs hc hL
    ((incE G v).toList.map (fun e => (e, (Bv G q o v e).val)))
    (fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact mem_toList.1 he) (one_mem_MS _)).1
  rw [← Psi_one (β := β) (s := s) (ω := ω), h, mul_one]
  have hprod : (((incE G v).toList.map (fun e => (e, (Bv G q o v e).val))).map
      (fun p => xg G q K p.1 ^ p.2)).prod = AddMonoidAlgebra.single (Bv G q o v) 1 := by
    rw [List.map_map, single_Bv]
    exact prod_map_toList _ _
  rw [hprod, ← mul_one (AddMonoidAlgebra.single (Bv G q o v) (1 : K)),
    Psi_Bv hn hω hs hc v hL (one_mem_MS _)]
  rfl

/-- **(4.6), orthogonality on `U`.** -/
theorem eq46_orth (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (hL : 1 ≤ L) (e : G.edgeSet) {a b : ZMod q} (hab : a ≠ b) :
    ∀ u ∈ Usp G q o s K L, Tsh G q o β s ω (e, a) (Tsh G q o β s ω (e, b) u) = 0 := by
  have hS : ({e} : Finset G.edgeSet).card ≤ L := by rw [card_singleton]; exact hL
  have hU := U_ext (L := L) (s := s)
    (A := Tsh G q o β s ω (e, a) * Tsh G q o β s ω (e, b)) (B := 0) (fun c hc => by
      rw [Module.End.mul_apply, ← Psi_one (β := β) (s := s) (ω := ω),
        Tsh_Psi hn hω hs hc hS (mem_singleton_self e) (one_mem_MS _),
        Tsh_Psi hn hω hs hc hS (mem_singleton_self e)
          (mul_mem_MS (tA_mem_MS (mem_singleton_self e)) (one_mem_MS _)),
        ← mul_assoc, tA_orth hω e hab, zero_mul, map_zero, LinearMap.zero_apply])
  intro u hu
  exact hU u hu

/-- **(4.6), idempotence on `U`.** -/
theorem eq46_idem (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (hL : 1 ≤ L) (i : TVar G q) :
    ∀ u ∈ Usp G q o s K L, Tsh G q o β s ω i (Tsh G q o β s ω i u) = Tsh G q o β s ω i u := by
  have hS : ({i.1} : Finset G.edgeSet).card ≤ L := by rw [card_singleton]; exact hL
  have hU := U_ext (L := L) (s := s)
    (A := Tsh G q o β s ω i * Tsh G q o β s ω i) (B := Tsh G q o β s ω i) (fun c hc => by
      rw [Module.End.mul_apply, ← Psi_one (β := β) (s := s) (ω := ω),
        Tsh_Psi hn hω hs hc hS (mem_singleton_self _) (one_mem_MS _),
        Tsh_Psi hn hω hs hc hS (mem_singleton_self _)
          (mul_mem_MS (tA_mem_MS (mem_singleton_self _)) (one_mem_MS _)),
        ← mul_assoc, tA_idem hω])
  intro u hu
  exact hU u hu

/-- **(4.6), the projections for one edge sum to the identity on `U`.** -/
theorem eq46_sum (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (hL : 1 ≤ L) (e : G.edgeSet) :
    ∀ u ∈ Usp G q o s K L, ∑ a : ZMod q, Tsh G q o β s ω (e, a) u = u := by
  have hS : ({e} : Finset G.edgeSet).card ≤ L := by rw [card_singleton]; exact hL
  have hU := U_ext (L := L) (s := s)
    (A := ∑ a : ZMod q, Tsh G q o β s ω (e, a)) (B := 1) (fun c hc => by
      rw [LinearMap.sum_apply, ← Psi_one (β := β) (s := s) (ω := ω)]
      rw [sum_congr rfl (fun a _ => Tsh_Psi (i := (e, a)) hn hω hs hc hS (mem_singleton_self e)
        (one_mem_MS _))]
      rw [← map_sum, ← sum_mul, sum_tA hω, one_mul]
      rfl)
  intro u hu
  have := hU u hu
  rwa [LinearMap.sum_apply] at this

/-- **(4.6), `X_e T_{e,a} = ω^a T_{e,a}` on `U`.** -/
theorem eq46_shift (hn : 0 < Fintype.card ι) (hω : IsPrimitiveRoot ω q) (hs : XEquiv G q o s)
    {L : ℕ} (hL : 1 ≤ L) (e : G.edgeSet) (a : ZMod q) :
    ∀ u ∈ Usp G q o s K L,
      Xop G q o β s ω e (Tsh G q o β s ω (e, a) u) = ep q ω a • Tsh G q o β s ω (e, a) u := by
  have hS : ({e} : Finset G.edgeSet).card ≤ L := by rw [card_singleton]; exact hL
  have hU := U_ext (L := L) (s := s)
    (A := Xop G q o β s ω e * Tsh G q o β s ω (e, a))
    (B := ep q ω a • Tsh G q o β s ω (e, a)) (fun c hc => by
      rw [Module.End.mul_apply, LinearMap.smul_apply, ← Psi_one (β := β) (s := s) (ω := ω),
        Tsh_Psi hn hω hs hc hS (mem_singleton_self e) (one_mem_MS _),
        Xop_Psi hn hω hs hc hS (mem_singleton_self e)
          (mul_mem_MS (tA_mem_MS (mem_singleton_self e)) (one_mem_MS _)),
        ← mul_assoc, mul_one, mul_one]
      have := x_mul_tt hω (xg_pow_q (K := K) e) a
      rw [show tA G q ω (e, a) = tt q ω (xg G q K e) a from rfl, this, map_smul])
  intro u hu
  exact hU u hu

/-! ### T5. `dim U ≥ dim V / 2` -/

theorem finrank_V : Module.finrank K (Omega G q o → K) = Fintype.card (Omega G q o) :=
  Module.finrank_fintype_fun_eq_card K

private theorem wm__gh_jkivilin_536f7510_25 : True := trivial

theorem finrank_U (L : ℕ) :
    Module.finrank K (Usp G q o s K L)
      = Fintype.card {w : Omega G q o // XGood G q L s (Quotient.out w)} := by
  unfold Usp
  have : (fun w : {w : Omega G q o // XGood G q L s (Quotient.out w)} => vb G q o K w.1)
      = (Pi.basisFun K (Omega G q o)) ∘ Subtype.val := by
    funext w; simp [vb, Pi.basisFun_apply]
  rw [this, finrank_span_eq_card ((Pi.basisFun K _).linearIndependent.comp _
    Subtype.val_injective)]

theorem card_good (hs : XEquiv G q o s) (L : ℕ) :
    (univ.filter (fun x => XGood G q L s x)).card
      = Nat.card (cobRange G q o)
        * Fintype.card {w : Omega G q o // XGood G q L s (Quotient.out w)} := by
  set t : Set (Omega G q o) := {w | XGood G q L s (Quotient.out w)} with ht
  have hpre : (QuotientAddGroup.mk ⁻¹' t : Set (ELab G q)) = {x | XGood G q L s x} := by
    ext x
    simp only [Set.mem_preimage, ht, Set.mem_setOf_eq]
    exact good_out_iff hs L x
  have h1 := Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet (cobRange G q o) t)
  rw [Nat.card_prod, hpre] at h1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact h1

theorem card_ELab_eq :
    Fintype.card (ELab G q) = Fintype.card (Omega G q o) * Nat.card (cobRange G q o) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _

theorem half_dim (hs : XEquiv G q o s) (L : ℕ)
    (hhalf : (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) :
    Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K (Usp G q o s K L) := by
  rw [finrank_V, finrank_U]
  rw [card_good hs, card_ELab_eq] at hhalf
  have hH : 0 < Nat.card (cobRange G q o) := Nat.card_pos
  have hH' : (0 : ℝ) < Nat.card (cobRange G q o) := by exact_mod_cast hH
  have : ((Fintype.card (Omega G q o) : ℕ) : ℝ)
      ≤ 2 * (Fintype.card {w : Omega G q o // XGood G q L s (Quotient.out w)} : ℝ) := by
    push_cast at hhalf
    nlinarith
  exact_mod_cast this

/-! ## T7. Lemma 4.2 for any graph -/

/-- **Xiao's Lemma 4.2 on an arbitrary finite simple graph.** If `s` satisfies (4.1) and at least
half of all edge labelings are good (4.2) with parameter `L`, then for every `D` with
`q ≤ D ≤ L` and every vertex degree at most `D`, the Tseitin CNF with any charge `β` has a local
evaluation through degree `D` on `V = K^Ω` (Definition 3.1), with `dim U ≥ dim V / 2`. Here `K` is
any field with an element `ω` of multiplicative order `q`, and the graph has at least two vertices.
Neither connectivity nor the value of the total charge is assumed. -/
theorem lemma42 (hn : 2 ≤ Fintype.card ι) (hω : IsPrimitiveRoot ω q) (β : ι → ZMod q)
    (hs : XEquiv G q o s) {L D : ℕ} (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hhalf : (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) :
    ∃ E : LocalEval K (Omega G q o → K) (tseitin G q o β) D,
      0 < Module.finrank K (Omega G q o → K) ∧
      Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K E.U := by
  have hn0 : 0 < Fintype.card ι := by omega
  refine ⟨⟨Tsh G q o β s ω, Usp G q o s K L, setDep_U hn0 hω hs hDL,
    fun C hC => (totalDegree_fC C).trans (card_clause_le hqD hdeg hC),
    kill_U hn hω hs hDL hqD hdeg⟩, ?_, half_dim hs L hhalf⟩
  rw [finrank_V]
  exact Fintype.card_pos

end Construction

/-! ## Side results: connectivity is implied; small graphs are vacuous; `n ≥ 2` is needed -/

section Side

open Classical

variable {G : SimpleGraph ι} [DecidableRel G.Adj] {q : ℕ} [NeZero q] {o : Orient ι}

/-- (4.1) forces connectivity when `q ≥ 2`: for a disconnected graph the indicator `g` of one
component has `B^T g = 0`, and (4.1) would make `g` constant. -/
theorem connected_of_XEquiv [Nonempty ι] (hq : 2 ≤ q) {s : ELab G q → ι → ZMod q}
    (hs : XEquiv G q o s) : G.Connected := by
  haveI : Fact (1 < q) := ⟨by omega⟩
  refine ⟨fun u w => ?_⟩
  by_contra huw
  let g : ι → ZMod q := fun i => if G.Reachable u i then 1 else 0
  have hcob : cob G q o g = 0 := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : G.Adj i j := G.mem_edgeSet.1 he
      have hr : G.Reachable u i ↔ G.Reachable u j :=
        ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
      have hij : g i = g j := by
        simp only [g]
        by_cases h : G.Reachable u i
        · rw [if_pos h, if_pos (hr.1 h)]
        · rw [if_neg h, if_neg (fun h' => h (hr.2 h'))]
      show cobVal q o g s(i, j) = 0
      rw [cobVal_mk, hij, sub_self, ite_self]
  obtain ⟨t, ht⟩ := hs 0 g
  rw [hcob, add_zero] at ht
  have hu := ht u
  have hw := ht w
  have hgu : g u = 1 := if_pos (SimpleGraph.Reachable.refl u)
  have hgw : g w = 0 := if_neg huw
  rw [hgu] at hu
  rw [hgw] at hw
  have ht0 : t = 0 := by linear_combination -hw
  have h10 : (1 : ZMod q) = 0 := by linear_combination -hu - ht0
  exact one_ne_zero h10

/-- A good labeling, with `L` at least the degree of some vertex, forces `n ≥ 20`: the
perturbation `a = B^T 1_v` gives `s(c + a) - s(c) = 1_v + const`, which is at distance `1` from
the constants (or `n - 1`). -/
theorem good_forces_large (hq : 2 ≤ q) (hn : 2 ≤ Fintype.card ι) {s : ELab G q → ι → ZMod q}
    (hs : XEquiv G q o s) {L : ℕ} {c : ELab G q} (hc : XGood G q L s c) (v : ι)
    (hv : G.degree v ≤ L) : 20 ≤ Fintype.card ι := by
  haveI : Fact (1 < q) := ⟨by omega⟩
  have ha : (esupp G q (Bv G q o v)).card ≤ L :=
    ((card_le_card (esupp_Bv G q o v)).trans (le_of_eq (card_incE v))).trans hv
  obtain ⟨t, ht⟩ := hc _ ha
  obtain ⟨t', ht'⟩ := hs c (Pi.single v 1)
  have hfilt : univ.filter (fun i => s (c + Bv G q o v) i - s c i ≠ t)
      = univ.filter (fun i => (Pi.single v (1 : ZMod q) : ι → ZMod q) i + t' ≠ t) := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_26
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [Bv, ht' i]
    constructor <;> intro h h' <;> apply h <;> linear_combination h'
  rw [hfilt] at ht
  have hnR : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  by_cases htt : t' = t
  · have h1 : univ.filter (fun i => (Pi.single v (1 : ZMod q) : ι → ZMod q) i + t' ≠ t) = {v} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, htt]
      by_cases hi : i = v
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi, hi]
    rw [h1, card_singleton] at ht
    have : (20 : ℝ) ≤ Fintype.card ι := by push_cast at ht; linarith
    exact_mod_cast this
  · exfalso
    have hsub : univ.erase v
        ⊆ univ.filter (fun i => (Pi.single v (1 : ZMod q) : ι → ZMod q) i + t' ≠ t) := by
      intro i hi
      rw [mem_erase] at hi
      simp [Pi.single_eq_of_ne hi.1, htt]
    have h3 := card_le_card hsub
    rw [card_erase_of_mem (mem_univ v), card_univ] at h3
    have h2 : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ Fintype.card ι / 20 :=
      le_trans (by exact_mod_cast h3) ht
    rw [Nat.cast_sub (by omega)] at h2
    push_cast at h2
    linarith

/-- **Small graphs are vacuous.** On a graph with `2 ≤ n < 20` vertices and `L` at least every
vertex degree (as `lemma42` requires), no labeling is good; so the hypothesis "half of all
labelings are good" fails, e.g. for the triangle and the 4-cycle. -/
theorem lemma42_vacuous_small (hq : 2 ≤ q) (hn : 2 ≤ Fintype.card ι)
    (h20 : Fintype.card ι < 20) {s : ELab G q → ι → ZMod q} (hs : XEquiv G q o s) {L : ℕ}
    (hdeg : ∀ v, G.degree v ≤ L) :
    ¬ ((Fintype.card (ELab G q) : ℝ)
        ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) := by
  obtain ⟨v⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hnone : univ.filter (fun x => XGood G q L s x) = ∅ := by
    apply filter_false_of_mem
    intro c _ hc
    have := good_forces_large hq hn hs hc v (hdeg v)
    omega
  rw [hnone, card_empty]
  have : (0 : ℝ) < Fintype.card (ELab G q) := by exact_mod_cast Fintype.card_pos
  push_cast
  linarith

/-- On a one-vertex graph with nonzero charge, every local evaluation of the Tseitin CNF has
`U = 0`: the vertex clause is the empty clause, with violation polynomial `1`. -/
theorem one_vertex_U_bot (hι : Fintype.card ι = 1) {K : Type} [Field K] {β : ι → ZMod q}
    (hβ : ∀ v, β v ≠ 0) {D : ℕ} {V : Type} [AddCommGroup V] [Module K V]
    (E : LocalEval K V (tseitin G q o β) D) : E.U = ⊥ := by
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 hι
  have hinc : incE G v = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨e, he⟩ _
    induction e using Sym2.ind with
    | _ i j =>
      exact G.ne_of_adj (G.mem_edgeSet.1 he) ((hv i).trans (hv j).symm)
  have hC : (∅ : Clause (TVar G q)) ∈ tseitin G q o β := by
    refine Or.inr (Or.inr ⟨v, 0, ?_, ?_⟩)
    · rw [hinc, sum_empty]; exact (hβ v).symm
    · rw [vertexCl, hinc, image_empty]
  rw [eq_bot_iff]
  intro u hu
  have h := E.kill _ hC u hu
  have h1 : fC K (∅ : Clause (TVar G q)) = 1 := by simp [fC]
  rw [h1] at h
  unfold polyOp at h
  rw [MvPolynomial.support_one, sum_singleton] at h
  simpa [canonOrd, wordOp] using h

/-- **The hypothesis `n ≥ 2` of `lemma42` cannot be dropped.** On one vertex, `s = 0` satisfies
(4.1), every labeling is good, yet with nonzero charge no local evaluation with
`dim U ≥ dim V / 2 > 0` exists. -/
theorem one_vertex_counterexample (hι : Fintype.card ι = 1) {K : Type} [Field K]
    {β : ι → ZMod q} (hβ : ∀ v, β v ≠ 0) (L D : ℕ) :
    XEquiv G q o (fun _ _ => 0) ∧
    (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L (fun _ _ => 0) x)).card : ℝ) ∧
    ¬ ∃ E : LocalEval K (Omega G q o → K) (tseitin G q o β) D,
      0 < Module.finrank K (Omega G q o → K) ∧
      Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K E.U := by
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 hι
  refine ⟨?_, ?_, ?_⟩
  · intro x g
    refine ⟨-g v, fun i => ?_⟩
    rw [hv i]; ring
  · have hall : univ.filter (fun x => XGood G q L (fun _ _ => (0 : ZMod q)) x) = univ := by
      apply filter_true_of_mem
      intro x _ a _
      refine ⟨0, ?_⟩
      simp
      positivity
    rw [hall, card_univ]
    have : (0 : ℝ) ≤ Fintype.card (ELab G q) := by positivity
    linarith
  · rintro ⟨E, h0, h1⟩
    rw [one_vertex_U_bot hι hβ E, finrank_bot] at h1
    omega

/-- Over a field, the violation polynomial of a clause has degree exactly its width. -/
theorem totalDegree_fC_eq {K Var : Type} [Field K] (C : Clause Var) :
    (fC K C).totalDegree = C.card ∧ fC K C ≠ 0 := by
  unfold fC
  induction C using Finset.induction_on with
  | empty => simp
  | @insert l C hl ih =>
    rw [prod_insert hl, card_insert_of_notMem hl]
    have h1 : (if l.2 then 1 - MvPolynomial.X l.1 else MvPolynomial.X l.1 : MvPolynomial Var K)
        ≠ 0 ∧ (if l.2 then 1 - MvPolynomial.X l.1 else MvPolynomial.X l.1 :
          MvPolynomial Var K).totalDegree = 1 := by
      have hd : (1 - MvPolynomial.X l.1 : MvPolynomial Var K).totalDegree = 1 := by
        rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt]
        · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
        · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X,
            MvPolynomial.totalDegree_one]
          exact Nat.zero_lt_one
      split_ifs
      · refine ⟨fun h => ?_, hd⟩
        rw [h, MvPolynomial.totalDegree_zero] at hd
        exact zero_ne_one hd
      · exact ⟨MvPolynomial.X_ne_zero _, MvPolynomial.totalDegree_X _⟩
    refine ⟨?_, mul_ne_zero h1.1 ih.2⟩
    rw [MvPolynomial.totalDegree_mul_of_isDomain h1.1 ih.2, h1.2, ih.1, add_comm]

private theorem wm__gh_jkivilin_536f7510_26 : True := trivial

theorem Bv_on [Fact (1 < q)] {v : ι} {e : G.edgeSet} (he : e ∈ incE G v) :
    Bv G q o v e ≠ 0 := by
  obtain ⟨e, hE⟩ := e
  have hv : v ∈ e := (mem_filter.1 he).2
  clear he
  revert hE hv
  induction e using Sym2.ind with
  | _ i j =>
    intro hE hv
    have hij : i ≠ j := G.ne_of_adj (G.mem_edgeSet.1 hE)
    show cobVal q o (Pi.single v 1) s(i, j) ≠ 0
    rw [cobVal_mk]
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · split_ifs <;> simp [Pi.single_apply, hij, hij.symm]
    · split_ifs <;> simp [Pi.single_apply, hij, hij.symm]

/-- The degree hypotheses of `lemma42` are forced by Definition 3.1 for the Tseitin CNF: an edge
forces `q ≤ D`, and (for `q ≥ 2`) every vertex degree is at most `D`. -/
theorem degree_hyps_necessary {K : Type} [Field K] {β : ι → ZMod q} {D : ℕ} {V : Type}
    [AddCommGroup V] [Module K V] (E : LocalEval K V (tseitin G q o β) D) :
    (Nonempty G.edgeSet → q ≤ D) ∧ (2 ≤ q → ∀ v, G.degree v ≤ D) := by
  constructor
  · rintro ⟨e⟩
    have h := E.deg _ (Or.inl ⟨e, rfl⟩)
    rw [(totalDegree_fC_eq _).1, edgePos,
      card_image_of_injective _ (fun a b h => (Prod.mk.inj (Prod.mk.inj h).1).2), card_univ,
      ZMod.card] at h
    exact h
  · intro hq v
    haveI : Fact (1 < q) := ⟨by omega⟩
    rcases (incE G v).eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
    · rw [← card_incE, h0, card_empty]; exact Nat.zero_le _
    · have hB : Bv G q o v e0 ≠ 0 := Bv_on he0
      have hy : ∃ y : ELab G q, ∑ e ∈ incE G v, Bv G q o v e * y e ≠ β v := by
        by_contra hall
        push Not at hall
        have h0 := hall 0
        have h1 := hall (Pi.single e0 1)
        simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h0
        rw [sum_eq_single e0 (fun e _ he => by simp [Pi.single_apply, he])
          (fun h => absurd he0 h)] at h1
        simp only [Pi.single_eq_same, mul_one] at h1
        exact hB (h1.trans h0.symm)
      obtain ⟨y, hy⟩ := hy
      have h := E.deg _ (Or.inr (Or.inr ⟨v, y, hy, rfl⟩))
      rw [(totalDegree_fC_eq _).1, vertexCl,
        card_image_of_injective _ (fun a b h => (Prod.mk.inj (Prod.mk.inj h).1).1),
        card_incE] at h
      exact h

end Side

/-! ## The paper's form: `D = L`, and characteristic `p ∤ q` -/

section Corollaries

open Classical

variable {G : SimpleGraph ι} [DecidableRel G.Adj] {q : ℕ} [NeZero q] {o : Orient ι}

/-- `lemma42` with `D = L`, as in the paper ("local evaluation through degree `L`"). -/
theorem lemma42_L (hn : 2 ≤ Fintype.card ι) {K : Type} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω q) (β : ι → ZMod q) {s : ELab G q → ι → ZMod q}
    (hs : XEquiv G q o s) {L : ℕ} (hqL : q ≤ L) (hdeg : ∀ v, G.degree v ≤ L)
    (hhalf : (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) :
    ∃ E : LocalEval K (Omega G q o → K) (tseitin G q o β) L,
      0 < Module.finrank K (Omega G q o → K) ∧
      Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K E.U :=
  lemma42 hn hω β hs le_rfl hqL hdeg hhalf

/-- **Lemma 4.2 in characteristic `p`.** For a prime `p` not dividing `q`, the field
`K = \overline{F_p}` (characteristic `p`) carries an element of order `q`, and the conclusion of
`lemma42` holds over it. -/
theorem lemma42_charP (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (hn : 2 ≤ Fintype.card ι)
    (β : ι → ZMod q) {s : ELab G q → ι → ZMod q} (hs : XEquiv G q o s) {L D : ℕ}
    (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hhalf : (Fintype.card (ELab G q) : ℝ)
      ≤ 2 * ((univ.filter (fun x => XGood G q L s x)).card : ℝ)) :
    ∃ (K : Type) (_ : Field K), CharP K p ∧
      ∃ E : LocalEval K (Omega G q o → K) (tseitin G q o β) D,
        0 < Module.finrank K (Omega G q o → K) ∧
        Module.finrank K (Omega G q o → K) ≤ 2 * Module.finrank K E.U := by
  haveI : NeZero (q : ZMod p) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpq⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) q
  haveI : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  exact ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance,
    lemma42 hn hω β hs hDL hqD hdeg hhalf⟩

end Corollaries

end SP362


/-! ## T8 (q ≥ 3): the premise of 361 feeds Lemma 4.2 -/

namespace SP362B

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A 361 orientation as an SP362 orientation (the same fields). -/
def toO (o : SP361.Orient ι) : SP362.Orient ι := ⟨o.r, o.dec, o.tourn⟩

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q] (o : SP361.Orient ι)

theorem cob_eq (g : ι → ZMod q) : SP361.cob G q o g = SP362.cob G q (toO o) g := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ i j => rfl

theorem XEquiv_iff (s : SP361.ELab G q → ι → ZMod q) :
    SP361.XEquiv G q o s ↔ SP362.XEquiv G q (toO o) s := by
  unfold SP361.XEquiv SP362.XEquiv
  simp only [cob_eq G q o]

theorem XGood_iff (L : ℕ) (s : SP361.ELab G q → ι → ZMod q) (x : SP361.ELab G q) :
    SP361.XGood G q L s x ↔ SP362.XGood G q L s x := by
  unfold SP361.XGood SP362.XGood SP361.esupp SP362.esupp
  simp only [ne_eq]

open Classical in
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_27
theorem filter_eq (L : ℕ) (s : SP361.ELab G q → ι → ZMod q) :
    univ.filter (fun x => SP361.XGood G q L s x) = univ.filter (fun x => SP362.XGood G q L s x) := by
  ext x; simp only [mem_filter, mem_univ, true_and, XGood_iff]

open Classical in
/-- **T8, q ≥ 3.** The spectral hypotheses of 361 (`HypBe`) on at least `(1 - δS) q^m` edge
labelings with `δS + δF ≤ 1/2` give, for every `D` with `q ≤ D ≤ L` and maximum degree at most
`D`, a local evaluation of the Tseitin CNF (any charge) through degree `D` with
`dim U ≥ dim V / 2`, over any field with an element of order `q`. -/
theorem tseitin_local_eval (hq : 3 ≤ q) (hG : G.Connected) (hn : 2 ≤ Fintype.card ι) (L : ℕ)
    (Ω : Finset (SP361.ELab G q)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361.HypBe G q L δF (SP361.toQ G q o x))
    {K : Type} [Field K] {ω : K} (hω : IsPrimitiveRoot ω q) (β : ι → ZMod q) {D : ℕ}
    (hDL : D ≤ L) (hqD : q ≤ D) (hdeg : ∀ v, G.degree v ≤ D) :
    ∃ E : SP362.LocalEval K (SP362.Omega G q (toO o) → K) (SP362.tseitin G q (toO o) β) D,
      0 < Module.finrank K (SP362.Omega G q (toO o) → K) ∧
      Module.finrank K (SP362.Omega G q (toO o) → K) ≤ 2 * Module.finrank K E.U := by
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w, hE, hH⟩ := SP361.premise_lemma42_exact G q o hq hG L Ω hδF hδ hcard hΩ
  refine SP362.lemma42 hn hω β ((XEquiv_iff G q o _).1 hE) hDL hqD hdeg ?_
  rw [filter_eq G q L] at hH
  exact hH

end SP362B

#print axioms SP362.lemma42
#print axioms SP362.lemma42_charP
#print axioms SP362B.cob_eq
#print axioms SP362B.XEquiv_iff
#print axioms SP362B.XGood_iff
#print axioms SP362B.tseitin_local_eval
-- ===== END OF VERBATIM COPY OF 362 TseitinLocalEval.lean (sha256 2da578ba913fcd051de7116a892d4031aacd484039627715a972aea61efd4c01). Everything below is SP363. =====

/-! # SP363: Xiao's Proposition 3.2 (the body of `lean/Prop32.lean` after its 362 block, unchanged)
and the chain from 361/362's spectral hypotheses to the size bound. -/

set_option linter.deprecated false

private theorem wm__gh_jkivilin_536f7510_27 : True := trivial

noncomputable section

namespace SP363

open SP362

/-! ## S1. The proof system of Section 2.2 (our reading; NOTES.md §1 quotes the text) -/

/-- Formulas of Section 2.2: variable leaves, negations, disjunctions and modular tests
`MOD_{p,j}` with `j ∈ F_p`. Children are listed; the set reading of disjunctions, the multiset
reading of modular gates and the identification of a singleton disjunction with its child are
imposed by `Fm.Eqv`, which every rule applies to its premises and conclusion. -/
inductive Fm (p : ℕ) (α : Type) : Type
  | var : α → Fm p α
  | neg : Fm p α → Fm p α
  | disj : List (Fm p α) → Fm p α
  | mod : ZMod p → List (Fm p α) → Fm p α

namespace Fm

variable {p : ℕ} {α : Type}

/-- Tree node count, leaves included. -/
def size : Fm p α → ℕ
  | var _ => 1
  | neg X => 1 + size X
  | disj l => 1 + (l.map size).sum
  | mod _ l => 1 + (l.map size).sum

/-- Disjunctions and modular tests on a root-to-leaf path, maximized; negations add no depth. -/
def depth : Fm p α → ℕ
  | var _ => 0
  | neg X => depth X
  | disj l => 1 + (l.map depth).foldr max 0
  | mod _ l => 1 + (l.map depth).foldr max 0

/-- `⊥ = ⋁ ∅`. -/
def bot : Fm p α := disj []

/-- De Morgan conjunction `A ∧ B = ¬(¬A ∨ ¬B)`. -/
def and2 (A B : Fm p α) : Fm p α := neg (disj [neg A, neg B])

/-- `P ↔ Q` abbreviates `(¬P ∨ Q) ∧ (P ∨ ¬Q)`. -/
def iff (P Q : Fm p α) : Fm p α := and2 (disj [neg P, Q]) (disj [P, neg Q])

/-- The recurrence axiom (2.1) `Y ↔ ((X ∧ ¬B) ∨ (Z ∧ B))` with `X = MOD_{p,j}(𝒜)`,
`Y = MOD_{p,j}(𝒜, B)`, `Z = MOD_{p,j-1}(𝒜)`; the multiset `𝒜` is listed as `l`. -/
def recAx (j : ZMod p) (l : List (Fm p α)) (B : Fm p α) : Fm p α :=
  iff (mod j (l ++ [B])) (disj [and2 (mod j l) (neg B), and2 (mod (j - 1) l) B])

/-- The identifications of Section 2.2, as a congruence: disjunctions with the same set of
children (up to `Eqv`), modular gates with the same multiset of children (up to `Eqv`), and
`⋁{A} = A`. -/
inductive Eqv : Fm p α → Fm p α → Prop
  | refl (X : Fm p α) : Eqv X X
  | symm {X Y : Fm p α} : Eqv X Y → Eqv Y X
  | trans {X Y Z : Fm p α} : Eqv X Y → Eqv Y Z → Eqv X Z
  | negc {X Y : Fm p α} : Eqv X Y → Eqv (neg X) (neg Y)
  | disjc (l l' : List (Fm p α)) (f : Fin l.length → Fin l'.length)
      (g : Fin l'.length → Fin l.length)
      (hf : ∀ i, Eqv l[i] l'[f i]) (hg : ∀ i, Eqv l[g i] l'[i]) : Eqv (disj l) (disj l')
  | modc (j : ZMod p) (l l' : List (Fm p α)) (e : Fin l.length ≃ Fin l'.length)
      (h : ∀ i, Eqv l[i] l'[e i]) : Eqv (mod j l) (mod j l')
  | single (X : Fm p α) : Eqv (disj [X]) X

/-- Truth value under an assignment; a modular test is true when the number of true inputs is
`j` modulo `p`. -/
def eval (σ : α → Bool) : Fm p α → Bool
  | var a => σ a
  | neg X => !eval σ X
  | disj l => (l.map (eval σ)).any id
  | mod j l => decide ((((l.map (eval σ)).count true : ℕ) : ZMod p) = j)

theorem eval_disj (σ : α → Bool) (l : List (Fm p α)) :
    eval σ (disj l) = true ↔ ∃ x ∈ l, eval σ x = true := by
  simp [eval]

theorem eval_mod (σ : α → Bool) (j : ZMod p) (l : List (Fm p α)) :
    eval σ (mod j l) = true ↔ ((((l.map (eval σ)).count true : ℕ) : ZMod p) = j) := by
  simp [eval]

theorem eval_neg (σ : α → Bool) (X : Fm p α) : eval σ (neg X) = !eval σ X := by
  simp [eval]

theorem Eqv.disj_of {l l' : List (Fm p α)} (h1 : ∀ x ∈ l, ∃ y ∈ l', Eqv x y)
    (h2 : ∀ y ∈ l', ∃ x ∈ l, Eqv x y) : Eqv (Fm.disj l) (Fm.disj l') := by
  have hf : ∀ i : Fin l.length, ∃ j : Fin l'.length, Eqv l[i] l'[j] := by
    intro i
    obtain ⟨y, hy, he⟩ := h1 _ (List.getElem_mem i.2)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact ⟨⟨j, hj⟩, he⟩
  have hg : ∀ j : Fin l'.length, ∃ i : Fin l.length, Eqv l[i] l'[j] := by
    intro j
    obtain ⟨x, hx, he⟩ := h2 _ (List.getElem_mem j.2)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i, hi⟩, he⟩
  choose f hf using hf
  choose g hg using hg
  exact Eqv.disjc l l' f g hf hg

theorem Eqv.disj_perm {l l' : List (Fm p α)} (h : l.Perm l') : Eqv (Fm.disj l) (Fm.disj l') :=
  Eqv.disj_of (fun x hx => ⟨x, h.subset hx, Eqv.refl x⟩)
    (fun y hy => ⟨y, h.symm.subset hy, Eqv.refl y⟩)

theorem Eqv.disj_inv {l l' : List (Fm p α)} (f : Fin l.length → Fin l'.length)
    (g : Fin l'.length → Fin l.length) (hf : ∀ i, Eqv l[i] l'[f i])
    (hg : ∀ i, Eqv l[g i] l'[i]) :
    (∀ x ∈ l, ∃ y ∈ l', Eqv x y) ∧ (∀ y ∈ l', ∃ x ∈ l, Eqv x y) := by
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, List.getElem_mem _, hf ⟨i, hi⟩⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ⟨_, List.getElem_mem _, hg ⟨i, hi⟩⟩

/-- Sums over two lists matched by a bijection of positions agree. -/
theorem sum_map_of_equiv {β M : Type} [AddCommMonoid M] {l l' : List β}
    (e : Fin l.length ≃ Fin l'.length) (φ : β → M) (h : ∀ i, φ l[i] = φ l'[e i]) :
    (l.map φ).sum = (l'.map φ).sum := by
  rw [← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem,
    ← e.sum_comp (fun i => φ l'[(i : ℕ)])]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem count_true_eq_sum (bl : List Bool) :
    bl.count true = (bl.map (fun b => if b then 1 else 0)).sum := by
  induction bl with
  | nil => simp
  | cons b bl ih => cases b <;> simp [ih]; ring

theorem count_map_of_equiv {β : Type} {l l' : List β} (e : Fin l.length ≃ Fin l'.length)
    (φ : β → Bool) (h : ∀ i, φ l[i] = φ l'[e i]) :
    (l.map φ).count true = (l'.map φ).count true := by
  rw [count_true_eq_sum, count_true_eq_sum, List.map_map, List.map_map]
  refine sum_map_of_equiv e _ (fun i => ?_)
  have := h i
  simp only [Function.comp, this]

theorem eval_eqv (σ : α → Bool) {X Y : Fm p α} (h : Eqv X Y) : eval σ X = eval σ Y := by
  induction h with
  | refl X => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | negc _ ih => simp [eval_neg, ih]
  | disjc l l' f g hf hg ihf ihg =>
    rw [Bool.eq_iff_iff, eval_disj, eval_disj]
    constructor
    · rintro ⟨x, hx, hv⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨_, List.getElem_mem _, (ihf ⟨i, hi⟩) ▸ hv⟩
    · rintro ⟨y, hy, hv⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact ⟨_, List.getElem_mem _, (ihg ⟨i, hi⟩).symm ▸ hv⟩
  | modc j l l' e h ih =>
    rw [Bool.eq_iff_iff, eval_mod, eval_mod, count_map_of_equiv e (eval σ) ih]
  | single X => simp [eval]

end Fm

open Fm

section System

variable {p : ℕ} {Var Fr : Type}

/-- A literal as a formula: `(x, true) ↦ x`, `(x, false) ↦ ¬x`. -/
def litFm : Var × Bool → Fm p (Var ⊕ Fr)
  | (x, true) => var (Sum.inl x)
  | (x, false) => neg (var (Sum.inl x))

/-- An initial clause written as a line: the disjunction of its literals. -/
def clauseFm (C : Clause Var) : Fm p (Var ⊕ Fr) := disj (C.toList.map litFm)

/-- One inference of Section 2.2. `prev` lists the earlier lines; every premise is an earlier
line (cited any number of times), and premises and conclusion match their schemes up to `Eqv`.
Atoms are `Var ⊕ Fr`: `Sum.inl` for the variables of the CNF, `Sum.inr` for fresh variables. -/
inductive Step (F : Set (Clause Var)) (prev : List (Fm p (Var ⊕ Fr))) :
    Fm p (Var ⊕ Fr) → Prop
  /-- An initial clause. -/
  | init {Y} (C : Clause Var) (hC : C ∈ F) (h : Eqv Y (clauseFm C)) : Step F prev Y
  /-- Excluded middle `A ∨ ¬A`. -/
  | em {Y} (A : Fm p (Var ⊕ Fr)) (h : Eqv Y (disj [A, neg A])) : Step F prev Y
  /-- Weakening `A / A ∨ B`. -/
  | weak1 {Y} (X B : Fm p (Var ⊕ Fr)) (hX : X ∈ prev) (h : Eqv Y (disj [X, B])) : Step F prev Y
  /-- Weakening `⋁Γ / ⋁(Γ ∪ Δ)`. -/
  | weak2 {Y} (X : Fm p (Var ⊕ Fr)) (Γ Δ : List (Fm p (Var ⊕ Fr))) (hX : X ∈ prev)
      (hX' : Eqv X (disj Γ)) (h : Eqv Y (disj (Γ ++ Δ))) : Step F prev Y
  /-- Cut `⋁(Γ ∪ {A}), ⋁(Δ ∪ {¬A}) / ⋁(Γ ∪ Δ)`. -/
  | cut {Y} (X₁ X₂ A : Fm p (Var ⊕ Fr)) (Γ Δ : List (Fm p (Var ⊕ Fr))) (h₁ : X₁ ∈ prev)
      (h₂ : X₂ ∈ prev) (e₁ : Eqv X₁ (disj (Γ ++ [A]))) (e₂ : Eqv X₂ (disj (Δ ++ [neg A])))
      (h : Eqv Y (disj (Γ ++ Δ))) : Step F prev Y
  /-- Merging `⋁({⋁Γ} ∪ Δ) / ⋁(Γ ∪ Δ)` (a whole-line rule). -/
  | merge {Y} (X : Fm p (Var ⊕ Fr)) (Γ Δ : List (Fm p (Var ⊕ Fr))) (hX : X ∈ prev)
      (e : Eqv X (disj (disj Γ :: Δ))) (h : Eqv Y (disj (Γ ++ Δ))) : Step F prev Y
  /-- Unmerging `⋁(Γ ∪ Δ) / ⋁({⋁Γ} ∪ Δ)` (a whole-line rule). -/
  | unmerge {Y} (X : Fm p (Var ⊕ Fr)) (Γ Δ : List (Fm p (Var ⊕ Fr))) (hX : X ∈ prev)
      (e : Eqv X (disj (Γ ++ Δ))) (h : Eqv Y (disj (disj Γ :: Δ))) : Step F prev Y
  /-- The empty test `MOD_{p,0}()`. -/
  | mod0 {Y} (h : Eqv Y (mod 0 [])) : Step F prev Y
  /-- The empty test `¬MOD_{p,j}()` for `j ≠ 0`. -/
  | modj {Y} (j : ZMod p) (hj : j ≠ 0) (h : Eqv Y (neg (mod j []))) : Step F prev Y
  /-- The recurrence axiom (2.1). -/
  | recur {Y} (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr))
      (h : Eqv Y (recAx j l B)) : Step F prev Y
  /-- (2.2): `B ∨ X ∨ ¬Y`. -/
  | cl1 {Y} (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr))
      (h : Eqv Y (disj [B, mod j l, neg (mod j (l ++ [B]))])) : Step F prev Y
  /-- (2.2): `B ∨ ¬X ∨ Y`. -/
  | cl2 {Y} (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr))
      (h : Eqv Y (disj [B, neg (mod j l), mod j (l ++ [B])])) : Step F prev Y
  /-- (2.2): `¬B ∨ ¬Y ∨ Z`. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_28
  | cl3 {Y} (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr))
      (h : Eqv Y (disj [neg B, neg (mod j (l ++ [B])), mod (j - 1) l])) : Step F prev Y
  /-- (2.2): `¬B ∨ Y ∨ ¬Z`. -/
  | cl4 {Y} (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr))
      (h : Eqv Y (disj [neg B, mod j (l ++ [B]), neg (mod (j - 1) l)])) : Step F prev Y

/-- A list of lines, each obtained by a `Step` from the lines before it. -/
inductive Valid (F : Set (Clause Var)) : List (Fm p (Var ⊕ Fr)) → Prop
  | nil : Valid F []
  | snoc {L : List (Fm p (Var ⊕ Fr))} {Y : Fm p (Var ⊕ Fr)} :
      Valid F L → Step F L Y → Valid F (L ++ [Y])

/-- A refutation of `F` in the system of Section 2.2: a valid list of lines ending in `⊥`. -/
structure Refutation (p : ℕ) (F : Set (Clause Var)) (Fr : Type) where
  lines : List (Fm p (Var ⊕ Fr))
  valid : Valid F lines
  last : ∃ Y, lines.getLast? = some Y ∧ Eqv Y bot

/-- Size: the sum of the tree node counts of all written lines. -/
def Refutation.size {F : Set (Clause Var)} (R : Refutation p F Fr) : ℕ :=
  (R.lines.map Fm.size).sum

/-- Depth: the maximum depth of a line. -/
def Refutation.depth {F : Set (Clause Var)} (R : Refutation p F Fr) : ℕ :=
  (R.lines.map Fm.depth).foldr max 0

/-! ### S1(a): soundness -/

/-- `σ` satisfies every clause of `F` (on the variables of `F`; fresh variables are free). -/
def Sat (F : Set (Clause Var)) (σ : Var ⊕ Fr → Bool) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, σ (Sum.inl l.1) = l.2

private theorem wm__gh_jkivilin_536f7510_28 : True := trivial

theorem eval_litFm (σ : Var ⊕ Fr → Bool) (l : Var × Bool) :
    eval σ (litFm (p := p) l) = true ↔ σ (Sum.inl l.1) = l.2 := by
  obtain ⟨x, b⟩ := l
  cases b <;> simp [litFm, eval]

theorem eval_recAx (σ : α → Bool) (j : ZMod p) (l : List (Fm p α)) (B : Fm p α) :
    eval σ (recAx j l B) = true := by
  simp only [recAx, iff, and2, eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
    List.map_append, List.count_append, id]
  cases hB : eval σ B <;> simp [eq_sub_iff_add_eq]

theorem step_sound {F : Set (Clause Var)} {σ : Var ⊕ Fr → Bool} (hF : Sat F σ)
    {prev : List (Fm p (Var ⊕ Fr))} (hprev : ∀ X ∈ prev, eval σ X = true)
    {Y : Fm p (Var ⊕ Fr)} (h : Step F prev Y) : eval σ Y = true := by
  cases h with
  | init C hC h =>
    rw [eval_eqv σ h, clauseFm, eval_disj]
    obtain ⟨l, hl, hv⟩ := hF C hC
    exact ⟨litFm l, List.mem_map.2 ⟨l, Finset.mem_toList.2 hl, rfl⟩, (eval_litFm σ l).2 hv⟩
  | em A h =>
    rw [eval_eqv σ h]; cases hA : eval σ A <;> simp [eval, hA]
  | weak1 X B hX h =>
    rw [eval_eqv σ h, eval_disj]; exact ⟨X, by simp, hprev X hX⟩
  | weak2 X Γ Δ hX hX' h =>
    rw [eval_eqv σ h, eval_disj]
    have := hprev X hX
    rw [eval_eqv σ hX', eval_disj] at this
    obtain ⟨x, hx, hv⟩ := this
    exact ⟨x, List.mem_append_left _ hx, hv⟩
  | cut X₁ X₂ A Γ Δ h₁ h₂ e₁ e₂ h =>
    rw [eval_eqv σ h, eval_disj]
    have v1 := hprev X₁ h₁
    have v2 := hprev X₂ h₂
    rw [eval_eqv σ e₁, eval_disj] at v1
    rw [eval_eqv σ e₂, eval_disj] at v2
    obtain ⟨x, hx, hv⟩ := v1
    obtain ⟨y, hy, hw⟩ := v2
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨x, List.mem_append_left _ hx, hv⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨y, List.mem_append_right _ hy, hw⟩
    simp only [List.mem_singleton] at hx hy
    subst hx hy
    simp [eval_neg, hv] at hw
  | merge X Γ Δ hX e h =>
    rw [eval_eqv σ h, eval_disj]
    have v := hprev X hX
    rw [eval_eqv σ e, eval_disj] at v
    obtain ⟨x, hx, hv⟩ := v
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [eval_disj] at hv
      obtain ⟨y, hy, hw⟩ := hv
      exact ⟨y, List.mem_append_left _ hy, hw⟩
    · exact ⟨x, List.mem_append_right _ hx, hv⟩
  | unmerge X Γ Δ hX e h =>
    rw [eval_eqv σ h, eval_disj]
    have v := hprev X hX
    rw [eval_eqv σ e, eval_disj] at v
    obtain ⟨x, hx, hv⟩ := v
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨disj Γ, List.mem_cons_self .., (eval_disj σ Γ).2 ⟨x, hx, hv⟩⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, hv⟩
  | mod0 h => rw [eval_eqv σ h]; simp [eval]
  | modj j hj h => rw [eval_eqv σ h]; simp [eval, Ne.symm hj]
  | recur j l B h => rw [eval_eqv σ h]; exact eval_recAx σ j l B
  | cl1 j l B h =>
    rw [eval_eqv σ h]
    cases hB : eval σ B <;> simp [eval, hB, List.count_append]
  | cl2 j l B h =>
    rw [eval_eqv σ h]
    cases hB : eval σ B <;> simp [eval, hB, List.count_append]
  | cl3 j l B h =>
    rw [eval_eqv σ h]
    cases hB : eval σ B <;> simp [eval, hB, List.count_append, eq_sub_iff_add_eq]
  | cl4 j l B h =>
    rw [eval_eqv σ h]
    cases hB : eval σ B <;> simp [eval, hB, List.count_append, eq_sub_iff_add_eq]

theorem valid_sound {F : Set (Clause Var)} {σ : Var ⊕ Fr → Bool} (hF : Sat F σ)
    {L : List (Fm p (Var ⊕ Fr))} (h : Valid F L) : ∀ X ∈ L, eval σ X = true := by
  induction h with
  | nil => simp
  | snoc _ hs ih =>
    intro X hX
    rcases List.mem_append.1 hX with hX | hX
    · exact ih X hX
    · rw [List.mem_singleton.1 hX]; exact step_sound hF ih hs

/-- **S1(a) Soundness.** Every line of a valid derivation is true under any assignment that
satisfies the CNF; hence a CNF with a satisfying assignment has no refutation, whatever fresh
variables the refutation uses. -/
theorem no_refutation_of_sat {F : Set (Clause Var)} (σ₀ : Var → Bool)
    (hF : ∀ C ∈ F, ∃ l ∈ C, σ₀ l.1 = l.2) (R : Refutation p F Fr) : False := by
  have hS : Sat F (Sum.elim σ₀ (fun _ => false) : Var ⊕ Fr → Bool) := hF
  obtain ⟨Y, hY, he⟩ := R.last
  have := valid_sound hS R.valid Y (List.mem_of_getLast? hY)
  rw [eval_eqv _ he] at this
  simp [bot, eval] at this

end System

end SP363
namespace SP363

open SP362 Fm

/-! ### S1(b): explicit refutations -/

section Examples

variable {p : ℕ}

/-- The unsatisfiable CNF `{x}, {¬x}` on one variable. -/
def Fx : Set (Clause Unit) := {{((), true)}, {((), false)}}

/-- The variable `x` as a formula (no fresh variables: `Fr = Empty`). -/
abbrev xv : Fm p (Unit ⊕ Empty) := var (Sum.inl ())

theorem clauseFm_single (l : Unit × Bool) :
    clauseFm (p := p) (Fr := Empty) ({l} : Clause Unit) = disj [litFm l] := by
  simp [clauseFm]

theorem init_x : Step (p := p) Fx [] xv :=
  Step.init {((), true)} (by simp [Fx]) (by rw [clauseFm_single]; exact Eqv.symm (Eqv.single _))

theorem init_nx (L : List (Fm p (Unit ⊕ Empty))) : Step Fx L (neg xv) :=
  Step.init {((), false)} (by simp [Fx]) (by rw [clauseFm_single]; exact Eqv.symm (Eqv.single _))

/-- **S1(b), first refutation:** `x`, `¬x`, `⊥` (one cut). -/
def refX : Refutation p Fx Empty where
  lines := [xv, neg xv, bot]
  valid := by
    have h1 : Valid Fx [(xv : Fm p (Unit ⊕ Empty))] := Valid.snoc (L := []) Valid.nil init_x
    have h2 : Valid Fx [(xv : Fm p (Unit ⊕ Empty)), neg xv] :=
      Valid.snoc (L := [xv]) h1 (init_nx _)
    exact Valid.snoc (L := [xv, neg xv]) h2
      (Step.cut xv (neg xv) xv [] [] (by simp) (by simp) (Eqv.symm (Eqv.single _))
        (Eqv.symm (Eqv.single _)) (Eqv.refl _))
  last := ⟨bot, rfl, Eqv.refl _⟩

theorem refX_size : (refX (p := p)).size = 4 := by
  simp [Refutation.size, refX, Fm.size, bot]

theorem refX_depth : (refX (p := p)).depth = 1 := by
  simp [Refutation.depth, refX, Fm.depth, bot]

/-- **S1(b), second refutation of `{x}, {¬x}`, through MOD gates:** it uses the empty tests and
the clauses (2.2) `¬B ∨ Y ∨ ¬Z` and `B ∨ X ∨ ¬Y` with `𝒜 = ∅`, `j = 1`, `B = x`. -/
def refMod [Fact p.Prime] : Refutation p Fx Empty where
  lines := [mod 0 [], disj [neg xv, mod 1 [xv], neg (mod 0 [])], disj [neg xv, mod 1 [xv]], xv,
    mod 1 [xv], neg (mod 1 []), disj [xv, mod 1 [], neg (mod 1 [xv])], disj [xv, mod 1 []], xv,
    neg xv, bot]
  valid := by
    have h1 : Valid Fx [(mod 0 [] : Fm p (Unit ⊕ Empty))] :=
      Valid.snoc (L := []) Valid.nil (Step.mod0 (Eqv.refl _))
    have h2 := Valid.snoc h1 (Y := disj [neg xv, mod 1 [xv], neg (mod 0 [])])
      (Step.cl4 1 [] xv (by rw [sub_self]; exact Eqv.refl _))
    have h3 := Valid.snoc h2 (Y := disj [neg xv, mod 1 [xv]])
      (Step.cut (mod 0 []) (disj [neg xv, mod 1 [xv], neg (mod 0 [])]) (mod 0 [])
        [] [neg xv, mod 1 [xv]] (by simp) (by simp) (Eqv.symm (Eqv.single _)) (Eqv.refl _)
        (Eqv.refl _))
    have h4 := Valid.snoc h3 (Y := xv) (Step.init {((), true)} (by simp [Fx])
      (by rw [clauseFm_single]; exact Eqv.symm (Eqv.single _)))
    have h5 := Valid.snoc h4 (Y := mod 1 [xv])
      (Step.cut xv (disj [neg xv, mod 1 [xv]]) xv [] [mod 1 [xv]] (by simp) (by simp)
        (Eqv.symm (Eqv.single _)) (Eqv.disj_perm (List.Perm.swap _ _ _))
        (Eqv.symm (Eqv.single _)))
    have h6 := Valid.snoc h5 (Y := neg (mod 1 [])) (Step.modj 1 one_ne_zero (Eqv.refl _))
    have h7 := Valid.snoc h6 (Y := disj [xv, mod 1 [], neg (mod 1 [xv])])
      (Step.cl1 1 [] xv (Eqv.refl _))
    have h8 := Valid.snoc h7 (Y := disj [xv, mod 1 []])
      (Step.cut (mod 1 [xv]) (disj [xv, mod 1 [], neg (mod 1 [xv])]) (mod 1 [xv]) []
        [xv, mod 1 []] (by simp) (by simp) (Eqv.symm (Eqv.single _)) (Eqv.refl _) (Eqv.refl _))
    have h9 := Valid.snoc h8 (Y := xv)
      (Step.cut (disj [xv, mod 1 []]) (neg (mod 1 [])) (mod 1 []) [xv] [] (by simp) (by simp)
        (Eqv.refl _) (Eqv.symm (Eqv.single _)) (Eqv.symm (Eqv.single _)))
    have h10 := Valid.snoc h9 (Y := neg xv) (init_nx _)
    exact Valid.snoc h10 (Y := bot)
      (Step.cut xv (neg xv) xv [] [] (by simp) (by simp) (Eqv.symm (Eqv.single _))
        (Eqv.symm (Eqv.single _)) (Eqv.refl _))
  last := ⟨bot, rfl, Eqv.refl _⟩

theorem refMod_size [Fact p.Prime] : (refMod (p := p)).size = 31 := by
  simp [Refutation.size, refMod, Fm.size, bot]

theorem refMod_depth [Fact p.Prime] : (refMod (p := p)).depth = 2 := by
  simp [Refutation.depth, refMod, Fm.depth, bot]

/-- **The recurrence axiom (2.1) is usable:** from `Y ↔ Q` the system derives its first conjunct
`¬Y ∨ Q` in four more lines (excluded middle, weakening, unmerging, cut), for any CNF. -/
theorem recAx_first_conjunct {Var Fr : Type} (F : Set (Clause Var)) (j : ZMod p)
    (l : List (Fm p (Var ⊕ Fr))) (B : Fm p (Var ⊕ Fr)) :
    let Y := mod j (l ++ [B])
    let Q := disj [and2 (mod j l) (neg B), and2 (mod (j - 1) l) B]
    let E₁ := disj [neg Y, Q]
    let E₂ := disj [Y, neg Q]
    Valid F [recAx j l B, disj [E₁, neg E₁], disj [E₁, neg E₁, neg E₂],
      disj [disj [neg E₁, neg E₂], E₁], E₁] := by
  intro Y Q E₁ E₂
  have h1 : Valid F [recAx j l B] := Valid.snoc (L := []) Valid.nil (Step.recur j l B (Eqv.refl _))
  have h2 := Valid.snoc h1 (Y := disj [E₁, neg E₁]) (Step.em E₁ (Eqv.refl _))
  have h3 := Valid.snoc h2 (Y := disj [E₁, neg E₁, neg E₂])
    (Step.weak2 (disj [E₁, neg E₁]) [E₁, neg E₁] [neg E₂] (by simp) (Eqv.refl _) (Eqv.refl _))
  have h4 := Valid.snoc h3 (Y := disj [disj [neg E₁, neg E₂], E₁])
    (Step.unmerge (disj [E₁, neg E₁, neg E₂]) [neg E₁, neg E₂] [E₁] (by simp)
      (Eqv.disj_perm (List.perm_append_comm (l₁ := [E₁]) (l₂ := [neg E₁, neg E₂])))
      (Eqv.refl _))
  exact Valid.snoc h4 (Y := E₁)
    (Step.cut (disj [disj [neg E₁, neg E₂], E₁]) (recAx j l B) (disj [neg E₁, neg E₂]) [E₁] []
      (by simp) (by simp) (Eqv.disj_perm (List.Perm.swap _ _ _)) (Eqv.symm (Eqv.single _))
      (Eqv.symm (Eqv.single _)))

end Examples

end SP363
namespace SP363

open SP362
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_29

/-! ## S2. Boolean evaluation (the paragraph after Definition 3.1) -/

section S2

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {Var : Type}
  [DecidableEq Var]

/-- Set-dependence through degree `n` at `u`: words of length `≤ n` with the same set of
letters agree on `u` (property 1 of Definition 3.1 at a single vector). -/
def SetDepAt (T : Var → Module.End K V) (n : ℕ) (u : V) : Prop :=
  ∀ w w' : List Var, w.length ≤ n → w'.length ≤ n → w.toFinset = w'.toFinset →
    wordOp T w u = wordOp T w' u

/-- A vector `u` is Boolean-valued `x ↦ x ∈ {0,1}` coordinatewise. -/
def IsCube (x : Var → K) : Prop := ∀ i, x i = 0 ∨ x i = 1

/-- `f` and `g` agree on the Boolean cube. -/
def CubeEq (f g : MvPolynomial Var K) : Prop :=
  ∀ x : Var → K, IsCube x → MvPolynomial.eval x f = MvPolynomial.eval x g

private theorem wm__gh_jkivilin_536f7510_29 : True := trivial

theorem SetDepAt.mono {T : Var → Module.End K V} {n m : ℕ} {u : V} (h : SetDepAt T n u)
    (hmn : m ≤ n) : SetDepAt T m u :=
  fun w w' hw hw' he => h w w' (hw.trans hmn) (hw'.trans hmn) he

theorem SetDepAt.smul {T : Var → Module.End K V} {n : ℕ} {u : V} (h : SetDepAt T n u) (c : K) :
    SetDepAt T n (c • u) := by
  intro w w' hw hw' he
  rw [map_smul, map_smul, h w w' hw hw' he]

theorem SetDepAt.add {T : Var → Module.End K V} {n : ℕ} {u v : V} (hu : SetDepAt T n u)
    (hv : SetDepAt T n v) : SetDepAt T n (u + v) := by
  intro w w' hw hw' he
  rw [map_add, map_add, hu w w' hw hw' he, hv w w' hw hw' he]

theorem SetDepAt.zero {T : Var → Module.End K V} {n : ℕ} : SetDepAt T n (0 : V) := by
  intro w w' _ _ _; simp

theorem wordOp_append (T : Var → Module.End K V) (w w' : List Var) :
    wordOp T (w ++ w') = wordOp T w * wordOp T w' := by
  simp [wordOp, List.map_append, List.prod_append]

theorem wordOp_nil (T : Var → Module.End K V) : wordOp T [] = 1 := by simp [wordOp]

/-- Appending a word of length `k` on the right costs `k` degrees. -/
theorem SetDepAt.word {T : Var → Module.End K V} {n : ℕ} {u : V} (m : List Var)
    (h : SetDepAt T (n + m.length) u) : SetDepAt T n (wordOp T m u) := by
  intro w w' hw hw' he
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← wordOp_append, ← wordOp_append]
  apply h
  · simp; omega
  · simp; omega
  · simp [List.toFinset_append, he]

/-! ### Linearity of `polyOp` in the polynomial -/

theorem polyOp_eq_sum_of_subset (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V)
    (f : MvPolynomial Var K) (s : Finset (Var →₀ ℕ)) (hs : f.support ⊆ s) :
    polyOp ord T f = ∑ m ∈ s, f.coeff m • wordOp T (ord m) := by
  unfold polyOp
  apply Finset.sum_subset hs
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

theorem polyOp_add (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V)
    (f g : MvPolynomial Var K) : polyOp ord T (f + g) = polyOp ord T f + polyOp ord T g := by
  classical
  have h1 : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  rw [polyOp_eq_sum_of_subset ord T _ _ h1,
    polyOp_eq_sum_of_subset ord T f (f.support ∪ g.support) Finset.subset_union_left,
    polyOp_eq_sum_of_subset ord T g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, add_smul]

theorem polyOp_smul (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V) (c : K)
    (f : MvPolynomial Var K) : polyOp ord T (c • f) = c • polyOp ord T f := by
  classical
  have h1 : (c • f).support ⊆ f.support := MvPolynomial.support_smul
  rw [polyOp_eq_sum_of_subset ord T _ _ h1, polyOp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

theorem polyOp_zero (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V) :
    polyOp ord T (0 : MvPolynomial Var K) = 0 := by
  simp [polyOp]

theorem polyOp_neg (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V)
    (f : MvPolynomial Var K) : polyOp ord T (-f) = -polyOp ord T f := by
  have := polyOp_smul ord T (-1) f
  rw [neg_one_smul, neg_one_smul] at this
  exact this

theorem polyOp_sub (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V)
    (f g : MvPolynomial Var K) : polyOp ord T (f - g) = polyOp ord T f - polyOp ord T g := by
  rw [sub_eq_add_neg, polyOp_add, polyOp_neg, ← sub_eq_add_neg]

theorem polyOp_sum (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V) {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial Var K) :
    polyOp ord T (∑ i ∈ s, f i) = ∑ i ∈ s, polyOp ord T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyOp_add, ih]

theorem polyOp_monomial (ord : (Var →₀ ℕ) → List Var) (T : Var → Module.End K V)
    (j : Var →₀ ℕ) (c : K) : polyOp ord T (MvPolynomial.monomial j c) = c • wordOp T (ord j) := by
  classical
  rw [polyOp_eq_sum_of_subset ord T _ {j} MvPolynomial.support_monomial_subset,
    Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem polyOp_C (T : Var → Module.End K V) (c : K) :
    polyOp canonOrd T (MvPolynomial.C c : MvPolynomial Var K) = c • 1 := by
  rw [← MvPolynomial.monomial_zero', polyOp_monomial]
  simp [canonOrd, wordOp]

theorem polyOp_one (T : Var → Module.End K V) :
    polyOp canonOrd T (1 : MvPolynomial Var K) = 1 := by
  rw [← MvPolynomial.C_1, polyOp_C, one_smul]

theorem polyOp_X (T : Var → Module.End K V) (i : Var) :
    polyOp canonOrd T (MvPolynomial.X i : MvPolynomial Var K) = T i := by
  rw [MvPolynomial.X, polyOp_monomial, one_smul]
  simp [canonOrd, wordOp]

/-! ### Words of a monomial -/

theorem toFinset_canonOrd (m : Var →₀ ℕ) : (canonOrd m).toFinset = m.support := by
  unfold canonOrd
  rw [List.toFinset, Multiset.coe_toList, Finsupp.toFinset_toMultiset]

theorem card_support_le_deg (m : Var →₀ ℕ) : m.support.card ≤ m.sum (fun _ e => e) := by
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

theorem deg_add (m k : Var →₀ ℕ) :
    (m + k).sum (fun _ e => e) = m.sum (fun _ e => e) + k.sum (fun _ e => e) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- The word of a monomial on `u` depends only on its support (degree `≤ n`). -/
theorem word_canon_eq {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u)
    (m : Var →₀ ℕ) (hm : m.sum (fun _ e => e) ≤ n) :
    wordOp T (canonOrd m) u = wordOp T m.support.toList u := by
  apply hu
  · rw [length_canonOrd]; exact hm
  · rw [Finset.length_toList]; exact (card_support_le_deg m).trans hm
  · rw [toFinset_canonOrd, Finset.toList_toFinset]

/-! ### Uniqueness of multilinear interpolation, at the level of operators -/

theorem eval_indicator (S : Finset Var) (f : MvPolynomial Var K) :
    MvPolynomial.eval (fun i => if i ∈ S then (1 : K) else 0) f =
      ∑ m ∈ f.support.filter (fun m => m.support ⊆ S), f.coeff m := by
  rw [MvPolynomial.eval_eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  have : ∏ i ∈ m.support, (if i ∈ S then (1 : K) else 0) ^ m i =
      ∏ i ∈ m.support, (if i ∈ S then (1 : K) else 0) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : m i ≠ 0 := Finsupp.mem_support_iff.1 hi
    split_ifs <;> simp [hne]
  rw [this, Finset.prod_boole]
  by_cases h : m.support ⊆ S
  · rw [if_pos (fun i hi => h hi), if_pos h, mul_one]
  · rw [if_neg (fun h' => h (fun i hi => h' i hi)), if_neg h, mul_zero]

/-- If `f` vanishes on the Boolean cube then, for every set `S`, the sum of the coefficients of
the monomials with support exactly `S` is zero. -/
theorem fiber_sum_zero {f : MvPolynomial Var K}
    (hcube : ∀ x : Var → K, IsCube x → MvPolynomial.eval x f = 0) :
    ∀ S : Finset Var, ∑ m ∈ f.support.filter (fun m => m.support = S), f.coeff m = 0 := by
  intro S
  induction hS : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    have hx : IsCube (fun i => if i ∈ S then (1 : K) else 0) := by
      intro i; by_cases h : i ∈ S <;> simp [h]
    have h0 := hcube _ hx
    rw [eval_indicator] at h0
    have hsplit : ∑ m ∈ f.support.filter (fun m => m.support ⊆ S), f.coeff m =
        ∑ S' ∈ S.powerset, ∑ m ∈ f.support.filter (fun m => m.support = S'), f.coeff m := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := f.support.filter (fun m => m.support ⊆ S))
        (t := S.powerset) (g := fun m => m.support) (f := fun m => f.coeff m)]
      · apply Finset.sum_congr rfl
        intro S' hS'
        rw [Finset.filter_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        apply Finset.filter_congr
        intro m _
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ Finset.mem_powerset.1 hS', h⟩
      · intro m hm
        rw [Finset.mem_filter] at hm
        exact Finset.mem_powerset.2 hm.2
    rw [hsplit, ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self S)] at h0
    have hrest : ∑ S' ∈ S.powerset.erase S,
        ∑ m ∈ f.support.filter (fun m => m.support = S'), f.coeff m = 0 := by
      apply Finset.sum_eq_zero
      intro S' hS'
      rw [Finset.mem_erase, Finset.mem_powerset] at hS'
      exact ih S'.card (hS ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hS'.2, hS'.1⟩)) S' rfl
    rw [hrest, zero_add] at h0
    exact h0

/-- **Boolean evaluation (S2).** A polynomial of degree `≤ n` that vanishes on the Boolean cube
gives the zero vector at any `u` with set-dependence through degree `n`. -/
theorem polyOp_eq_zero_of_cube {T : Var → Module.End K V} {n : ℕ} {u : V}
    (hu : SetDepAt T n u) {f : MvPolynomial Var K} (hf : f.totalDegree ≤ n)
    (hcube : ∀ x : Var → K, IsCube x → MvPolynomial.eval x f = 0) :
    polyOp canonOrd T f u = 0 := by
  unfold polyOp
  rw [LinearMap.sum_apply]
  have hW : ∀ m ∈ f.support, (f.coeff m • wordOp T (canonOrd m)) u =
      f.coeff m • wordOp T m.support.toList u := by
    intro m hm
    rw [LinearMap.smul_apply, word_canon_eq hu m ((MvPolynomial.le_totalDegree hm).trans hf)]
  rw [Finset.sum_congr rfl hW]
  rw [← Finset.sum_fiberwise_of_maps_to (s := f.support) (t := f.support.image Finsupp.support)
    (g := Finsupp.support) (fun m hm => Finset.mem_image_of_mem _ hm)]
  apply Finset.sum_eq_zero
  intro S _
  have : ∑ m ∈ f.support with m.support = S, f.coeff m • wordOp T m.support.toList u =
      (∑ m ∈ f.support with m.support = S, f.coeff m) • wordOp T S.toList u := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [(Finset.mem_filter.1 hm).2]
  rw [this, fiber_sum_zero hcube S, zero_smul]

/-- **Boolean evaluation (S2).** Two polynomials of degree `≤ n` that agree on the Boolean cube
give the same vector at `u` (set-dependence through degree `n` at `u`). -/
theorem polyOp_cube_eq {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u)
    {f g : MvPolynomial Var K} (hf : f.totalDegree ≤ n) (hg : g.totalDegree ≤ n)
    (hfg : CubeEq f g) : polyOp canonOrd T f u = polyOp canonOrd T g u := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← polyOp_sub]
  apply polyOp_eq_zero_of_cube hu ((MvPolynomial.totalDegree_sub f g).trans (max_le hf hg))
  intro x hx
  rw [map_sub, hfg x hx, sub_self]

/-- **Products (S2).** At `u` with set-dependence through degree `n`, the product of the
operators of `f` and `g` is the operator of `f * g` when `deg f + deg g ≤ n`. -/
theorem polyOp_mul_apply {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u)
    {f g : MvPolynomial Var K} (hfg : f.totalDegree + g.totalDegree ≤ n) :
    polyOp canonOrd T f (polyOp canonOrd T g u) = polyOp canonOrd T (f * g) u := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_30
  have hfgsum : f * g = ∑ m ∈ f.support, ∑ k ∈ g.support,
      MvPolynomial.monomial (m + k) (f.coeff m * g.coeff k) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro k _
    rw [MvPolynomial.monomial_mul_monomial]
  rw [hfgsum, polyOp_sum, LinearMap.sum_apply]
  conv_lhs => rw [polyOp, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro m hm
  rw [polyOp_sum, LinearMap.sum_apply, LinearMap.smul_apply, polyOp, LinearMap.sum_apply,
    map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hdm := MvPolynomial.le_totalDegree hm
  have hdk := MvPolynomial.le_totalDegree hk
  rw [polyOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul,
    ← Module.End.mul_apply, ← wordOp_append]
  congr 1
  apply hu
  · rw [List.length_append, length_canonOrd, length_canonOrd]; omega
  · rw [length_canonOrd, deg_add]; omega
  · rw [List.toFinset_append, toFinset_canonOrd, toFinset_canonOrd, toFinset_canonOrd,
      Finsupp.support_add_eq_union]

/-- The set-dependence of a local evaluation, at each vector of `U`. -/
theorem le_setDepAt {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D) {u : V}
    (hu : u ∈ E.U) : SetDepAt E.T D u :=
  fun w w' hw hw' he => E.setDep u hu w w' hw hw' he

/-- **The paragraph after Definition 3.1, in Lean.** Two polynomials of degree at most `D` that
agree on the Boolean cube give the same operator on `U`. -/
theorem boolEval_U {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D)
    {f g : MvPolynomial Var K} (hf : f.totalDegree ≤ D) (hg : g.totalDegree ≤ D)
    (hfg : CubeEq f g) : ∀ u ∈ E.U, polyOp canonOrd E.T f u = polyOp canonOrd E.T g u :=
  fun _ hu => polyOp_cube_eq (le_setDepAt E hu) hf hg hfg

/-- **Ordered products, in Lean.** On `U`, the product of the operators of `f` and `g` is the
operator of `f g` when `deg f + deg g ≤ D` (iterate for longer products). -/
theorem boolEval_U_mul {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D)
    {f g : MvPolynomial Var K} (hfg : f.totalDegree + g.totalDegree ≤ D) :
    ∀ u ∈ E.U, polyOp canonOrd E.T f (polyOp canonOrd E.T g u) = polyOp canonOrd E.T (f * g) u :=
  fun _ hu => polyOp_mul_apply (le_setDepAt E hu) hfg

end S2

end SP363
namespace SP363

open SP362 Module

/-! ## S3. Section 3.1 and Lemma 3.3 (rank comparison) -/

section S3

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {Var : Type}
  [DecidableEq Var]

/-- Rank-nullity for a restriction: `dim F(Y) + dim (Y ∩ ker F) = dim Y`. -/
theorem finrank_map_add_inf_ker {X X' : Type} [AddCommGroup X] [Module K X] [AddCommGroup X']
    [Module K X'] (F : X →ₗ[K] X') (Y : Submodule K X) [FiniteDimensional K Y] :
    finrank K (Y.map F) + finrank K (Y ⊓ LinearMap.ker F : Submodule K X) = finrank K Y := by
  have h := LinearMap.finrank_range_add_finrank_ker (F.domRestrict Y)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e : ((LinearMap.ker F).comap Y.subtype) = (Y ⊓ LinearMap.ker F).comap Y.subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [e, (Submodule.comapSubtypeEquivOfLe (inf_le_left : Y ⊓ LinearMap.ker F ≤ Y)).finrank_eq]
    at h
  exact h

/-- `𝓜Y`: the span of the images of `Y` under the words of length at most `a` in the `T_i`,
the empty word (the identity) included. -/
def wspan (T : Var → Module.End K V) (a : ℕ) (Y : Submodule K V) : Submodule K V :=
  Submodule.span K {v | ∃ w : List Var, w.length ≤ a ∧ ∃ y ∈ Y, wordOp T w y = v}

private theorem wm__gh_jkivilin_536f7510_30 : True := trivial

theorem le_wspan (T : Var → Module.End K V) (a : ℕ) (Y : Submodule K V) : Y ≤ wspan T a Y := by
  intro y hy
  exact Submodule.subset_span ⟨[], by simp, y, hy, by simp [wordOp]⟩

theorem wspan_mono (T : Var → Module.End K V) (a : ℕ) {Y Y' : Submodule K V} (h : Y ≤ Y') :
    wspan T a Y ≤ wspan T a Y' := by
  apply Submodule.span_mono
  rintro v ⟨w, hw, y, hy, rfl⟩
  exact ⟨w, hw, y, h hy, rfl⟩

theorem word_mem_wspan (T : Var → Module.End K V) {a : ℕ} {Y : Submodule K V} {y : V}
    (hy : y ∈ Y) {w : List Var} (hw : w.length ≤ a) : wordOp T w y ∈ wspan T a Y :=
  Submodule.subset_span ⟨w, hw, y, hy, rfl⟩

/-- A polynomial of degree `≤ a` maps `Y` into `𝓜Y`. -/
theorem polyOp_mem_wspan (T : Var → Module.End K V) {a : ℕ} {Y : Submodule K V} {y : V}
    (hy : y ∈ Y) {f : MvPolynomial Var K} (hf : f.totalDegree ≤ a) :
    polyOp canonOrd T f y ∈ wspan T a Y := by
  unfold polyOp
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro m hm
  rw [LinearMap.smul_apply]
  apply Submodule.smul_mem
  apply word_mem_wspan T hy
  rw [length_canonOrd]
  exact (MvPolynomial.le_totalDegree hm).trans hf

/-- The monomial of a word. -/
def wordMono (w : List Var) : MvPolynomial Var K :=
  MvPolynomial.monomial (Multiset.toFinsupp (w : Multiset Var)) 1

theorem deg_toFinsupp (w : List Var) :
    (Multiset.toFinsupp (w : Multiset Var)).sum (fun _ e => e) = w.length := by
  rw [← length_canonOrd]
  unfold canonOrd
  rw [Multiset.toFinsupp_toMultiset, Multiset.length_toList, Multiset.coe_card]

theorem totalDegree_wordMono (w : List Var) :
    (wordMono (K := K) w).totalDegree = w.length := by
  rw [wordMono, MvPolynomial.totalDegree_monomial _ one_ne_zero, deg_toFinsupp]

/-- On a vector with set-dependence, a word acts as the operator of its monomial. -/
theorem wordOp_eq_polyOp {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u)
    (w : List Var) (hw : w.length ≤ n) :
    wordOp T w u = polyOp canonOrd T (wordMono w) u := by
  rw [wordMono, polyOp_monomial, one_smul]
  have hperm : (canonOrd (Multiset.toFinsupp (w : Multiset Var))).Perm w := by
    unfold canonOrd
    rw [Multiset.toFinsupp_toMultiset]
    exact Multiset.coe_eq_coe.1 (Multiset.coe_toList _)
  apply hu
  · exact hw
  · rw [hperm.length_eq]; exact hw
  · exact (List.toFinset_eq_of_perm _ _ hperm).symm

/-- **Section 3.1.** A nonzero `W ≤ U` minimizing `dim 𝓜W / dim W` (the minimum-growth argument
of Petridis), stated with cross-multiplication. -/
structure MinGrowth (T : Var → Module.End K V) (U : Submodule K V) (a : ℕ) where
  W : Submodule K V
  le : W ≤ U
  ne : W ≠ ⊥
  min : ∀ Y : Submodule K V, Y ≤ U → Y ≠ ⊥ →
    finrank K (wspan T a W) * finrank K Y ≤ finrank K (wspan T a Y) * finrank K W

variable [FiniteDimensional K V]

theorem exists_minGrowth (T : Var → Module.End K V) {U : Submodule K V} (a : ℕ) (hU : U ≠ ⊥) :
    Nonempty (MinGrowth T U a) := by
  classical
  set N := finrank K V
  let A : Set ℚ := {x | ∃ Y : Submodule K V, Y ≤ U ∧ Y ≠ ⊥ ∧
    x = (finrank K (wspan T a Y) : ℚ) / finrank K Y}
  have hfin : A.Finite := by
    apply Set.Finite.subset (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).image
      (fun mn : ℕ × ℕ => (mn.1 : ℚ) / mn.2)).finite_toSet
    rintro x ⟨Y, _, _, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(finrank K (wspan T a Y), finrank K Y),
      ⟨Nat.lt_succ_of_le (Submodule.finrank_le _), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩,
      rfl⟩
  obtain ⟨x, ⟨W, hWU, hW0, rfl⟩, hmin⟩ :=
    Set.exists_min_image A id hfin ⟨_, U, le_rfl, hU, rfl⟩
  refine ⟨⟨W, hWU, hW0, fun Y hYU hY0 => ?_⟩⟩
  have h := hmin _ ⟨Y, hYU, hY0, rfl⟩
  simp only [id] at h
  have hW : (0 : ℚ) < finrank K W := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => hW0 (Submodule.finrank_eq_zero.1 h0))
  have hY : (0 : ℚ) < finrank K Y := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => hY0 (Submodule.finrank_eq_zero.1 h0))
  rw [div_le_div_iff₀ hW hY] at h
  exact_mod_cast h

section MG

variable {T : Var → Module.End K V} {U : Submodule K V} {a : ℕ} (mg : MinGrowth T U a)

/-- `Z = 𝓜W`. -/
abbrev MinGrowth.Z : Submodule K V := wspan T a mg.W

theorem MinGrowth.W_le_Z : mg.W ≤ mg.Z := le_wspan T a mg.W

theorem finrank_pos_of_ne_bot {Y : Submodule K V} (h : Y ≠ ⊥) : 0 < finrank K Y :=
  Nat.pos_of_ne_zero (fun h0 => h (Submodule.finrank_eq_zero.1 h0))

theorem MinGrowth.finrank_W_pos : 0 < finrank K mg.W := finrank_pos_of_ne_bot mg.ne

/-- "Testing `U` shows that `1 ≤ r ≤ 2`" (upper half): `dim Z ≤ 2 dim W`. -/
theorem MinGrowth.finrank_Z_le (hU : finrank K V ≤ 2 * finrank K U) :
    finrank K mg.Z ≤ 2 * finrank K mg.W := by
  have hU0 : U ≠ ⊥ := fun h => by
    have := mg.le.trans h.le
    exact mg.ne (le_bot_iff.1 this)
  have h := mg.min U le_rfl hU0
  have h1 : finrank K (wspan T a U) ≤ finrank K V := Submodule.finrank_le _
  have hUpos : 0 < finrank K U := Nat.pos_of_ne_zero (fun h0 => hU0 (Submodule.finrank_eq_zero.1 h0))
  have : finrank K mg.Z * finrank K U ≤ 2 * finrank K mg.W * finrank K U := by
    calc finrank K mg.Z * finrank K U ≤ finrank K (wspan T a U) * finrank K mg.W := h
      _ ≤ finrank K V * finrank K mg.W := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * finrank K U * finrank K mg.W := Nat.mul_le_mul_right _ hU
      _ = 2 * finrank K mg.W * finrank K U := by ring
  exact Nat.le_of_mul_le_mul_right this hUpos

/-- "Testing `U` shows that `1 ≤ r ≤ 2`" (lower half): `dim W ≤ dim Z`. -/
theorem MinGrowth.finrank_W_le : finrank K mg.W ≤ finrank K mg.Z :=
  Submodule.finrank_mono mg.W_le_Z

/-- "Boolean evaluation holds on `Z` through degree `D − a`." -/
theorem MinGrowth.setDep_Z {D : ℕ} (hU : ∀ u ∈ U, SetDepAt T D u) (haD : a ≤ D) :
    ∀ z ∈ mg.Z, SetDepAt T (D - a) z := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, y, hy, rfl⟩ := hv
    exact SetDepAt.word w ((hU y (mg.le hy)).mono (by omega))
  | zero => exact SetDepAt.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

/-- **Lemma 3.3 (rank comparison).** For `F : V → V^s` with components polynomial operators of
degree at most `D − a`: `dim W · rank(F|Z) ≤ dim Z · rank(F|W)`, i.e. `rank(F|Z) ≤ r rank(F|W)`
with `r = dim Z / dim W`. -/
theorem lemma33 {D : ℕ} (hU : ∀ u ∈ U, SetDepAt T D u) (haD : a ≤ D) {ι : Type} [Fintype ι]
    (f : ι → MvPolynomial Var K) (hf : ∀ i, (f i).totalDegree ≤ D - a) :
    finrank K mg.W * finrank K (mg.Z.map (LinearMap.pi (fun i => polyOp canonOrd T (f i)))) ≤
      finrank K mg.Z * finrank K (mg.W.map (LinearMap.pi (fun i => polyOp canonOrd T (f i)))) := by
  set Fl := LinearMap.pi (fun i => polyOp canonOrd T (f i)) with hFl
  set Y := mg.W ⊓ LinearMap.ker Fl
  -- `𝓜Y ⊆ ker(F|Z)`: move each word to the left.
  have hMY : wspan T a Y ≤ mg.Z ⊓ LinearMap.ker Fl := by
    apply Submodule.span_le.2
    rintro v ⟨w, hw, y, hy, rfl⟩
    have hyW : y ∈ mg.W := hy.1
    have hy0 : Fl y = 0 := hy.2
    have hyU := hU y (mg.le hyW)
    refine ⟨word_mem_wspan T hyW hw, ?_⟩
    show Fl (wordOp T w y) = 0
    funext i
    have hFi : polyOp canonOrd T (f i) y = 0 := congrFun hy0 i
    show polyOp canonOrd T (f i) (wordOp T w y) = 0
    have hdw := totalDegree_wordMono (K := K) w
    rw [wordOp_eq_polyOp hyU w (by omega), polyOp_mul_apply hyU (by have := hf i; omega),
      mul_comm, ← polyOp_mul_apply hyU (by have := hf i; omega), hFi, map_zero]
  have hmin : finrank K mg.Z * finrank K Y ≤
      finrank K (mg.Z ⊓ LinearMap.ker Fl : Submodule K V) * finrank K mg.W := by
    by_cases hY0 : Y = ⊥
    · rw [hY0, finrank_bot, mul_zero]; exact Nat.zero_le _
    · calc finrank K mg.Z * finrank K Y ≤ finrank K (wspan T a Y) * finrank K mg.W :=
            mg.min Y (inf_le_left.trans mg.le) hY0
        _ ≤ finrank K (mg.Z ⊓ LinearMap.ker Fl : Submodule K V) * finrank K mg.W :=
            Nat.mul_le_mul_right _ (Submodule.finrank_mono hMY)
  have rnZ := finrank_map_add_inf_ker Fl mg.Z
  have rnW := finrank_map_add_inf_ker Fl mg.W
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_31
  nlinarith

/-- **Lemma 3.3**, in the paper's form with `r = dim Z / dim W` (real numbers). -/
theorem lemma33_real {D : ℕ} (hU : ∀ u ∈ U, SetDepAt T D u) (haD : a ≤ D) {ι : Type}
    [Fintype ι] (f : ι → MvPolynomial Var K) (hf : ∀ i, (f i).totalDegree ≤ D - a) :
    (finrank K (mg.Z.map (LinearMap.pi (fun i => polyOp canonOrd T (f i)))) : ℝ) ≤
      ((finrank K mg.Z : ℝ) / finrank K mg.W) *
        finrank K (mg.W.map (LinearMap.pi (fun i => polyOp canonOrd T (f i)))) := by
  have h := lemma33 mg hU haD f hf
  have hW : (0 : ℝ) < finrank K mg.W := by exact_mod_cast mg.finrank_W_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hW]
  have h' : ((finrank K mg.W * finrank K (mg.Z.map (LinearMap.pi (fun i => polyOp canonOrd T (f i))))
    : ℕ) : ℝ) ≤ ((finrank K mg.Z * finrank K (mg.W.map (LinearMap.pi
      (fun i => polyOp canonOrd T (f i)))) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

end MG

end S3

end SP363
namespace SP363

open SP362 Module

/-! ## S4. Lemma 3.4 (rank reduction) -/

section Claim

variable {K : Type} [Field K] {X : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

/-- The inductive step of the claim in the proof of Lemma 3.4, for the indices in `J` and any
`Y' ≤ Y`: some `0/1` combination `M` of the `G_i`, `i ∈ J`, has
`dim Y' ≤ 2 rank(M|Y') + dim(Y' ∩ ⋂_{i∈J} ker G_i)`. -/
theorem claim_gen {ι : Type} [DecidableEq ι] (G : ι → Module.End K X) (Y : Submodule K X)
    (hcomm : ∀ i j, ∀ y ∈ Y, G i (G j y) = G j (G i y))
    (hidem : ∀ i, ∀ y ∈ Y, G i (G i y) = G i y) (J : Finset ι) :
    ∀ Y' ≤ Y, ∃ c : ι → K, (∀ i, c i = 0 ∨ c i = 1) ∧
      finrank K Y' ≤ 2 * finrank K (Y'.map (∑ i ∈ J, c i • G i)) +
        finrank K (Y' ⊓ ⨅ i ∈ J, LinearMap.ker (G i) : Submodule K X) := by
  induction J using Finset.induction_on with
  | empty =>
    intro Y' _
    refine ⟨0, fun i => Or.inl rfl, ?_⟩
    have h1 : (Y' ⊓ ⨅ i ∈ (∅ : Finset ι), LinearMap.ker (G i) : Submodule K X) = Y' := by
      rw [inf_eq_left]; intro x _; simp
    rw [h1]
    exact Nat.le_add_left _ _
  | insert j J hj ih =>
    intro Y' hY'
    set Y'' : Submodule K X := Y' ⊓ LinearMap.ker (G j) with hY''
    have hY''Y : Y'' ≤ Y := inf_le_left.trans hY'
    obtain ⟨c, hc01, hc⟩ := ih Y'' hY''Y
    set M0 : Module.End K X := ∑ i ∈ J, c i • G i with hM0
    have hend : (Y'' ⊓ ⨅ i ∈ J, LinearMap.ker (G i) : Submodule K X) =
        Y' ⊓ ⨅ i ∈ insert j J, LinearMap.ker (G i) := by
      ext x
      simp only [hY'', Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
        Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun i hi => hi.elim (fun h => h ▸ h2) (h3 i)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 j (Or.inl rfl)⟩, fun i hi => h2 i (Or.inr hi)⟩
    have hM0ker : ∀ y ∈ Y'', G j (M0 y) = 0 := by
      intro y hy
      have hyY : y ∈ Y := hY''Y hy
      have hy0 : G j y = 0 := (Submodule.mem_inf.1 hy).2
      rw [hM0, LinearMap.sum_apply, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [LinearMap.smul_apply, map_smul, hcomm j i y hyY, hy0, map_zero, smul_zero]
    have ha : ∀ M : Module.End K X, (∀ y ∈ Y'', M y = M0 y) →
        finrank K (Y''.map M0) + finrank K ((Y'.map M).map (G j)) ≤ finrank K (Y'.map M) := by
      intro M hM
      have rn := finrank_map_add_inf_ker (G j) (Y'.map M)
      have hle : Y''.map M0 ≤ (Y'.map M ⊓ LinearMap.ker (G j) : Submodule K X) := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨⟨y, (Submodule.mem_inf.1 hy).1, hM y hy⟩, hM0ker y hy⟩
      have := Submodule.finrank_mono hle
      omega
    have hb : finrank K (Y'.map (G j)) ≤ finrank K ((Y'.map M0).map (G j)) +
        finrank K ((Y'.map (M0 + G j)).map (G j)) := by
      have hle : Y'.map (G j) ≤ (Y'.map M0).map (G j) ⊔ (Y'.map (M0 + G j)).map (G j) := by
        rintro _ ⟨y, hy, rfl⟩
        have hyY : y ∈ Y := hY' hy
        have e : G j y = G j ((M0 + G j) y) - G j (M0 y) := by
          rw [LinearMap.add_apply, map_add, hidem j y hyY]; abel
        rw [e]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
          (Submodule.mem_sup_left ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
      have h1 := Submodule.finrank_mono hle
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq ((Y'.map M0).map (G j))
        ((Y'.map (M0 + G j)).map (G j))
      omega
    have rnj := finrank_map_add_inf_ker (G j) Y'
    have hsum0 : ∑ i ∈ insert j J, Function.update c j 0 i • G i = M0 := by
      rw [Finset.sum_insert hj, Function.update_self, zero_smul, zero_add, hM0]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    have hsum1 : ∑ i ∈ insert j J, Function.update c j 1 i • G i = M0 + G j := by
      rw [Finset.sum_insert hj, Function.update_self, one_smul, add_comm, hM0]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (by rintro rfl; exact hj hi)]
    have h0 := ha M0 (fun _ _ => rfl)
    have h1 := ha (M0 + G j) (fun y hy => by
      rw [LinearMap.add_apply, (Submodule.mem_inf.1 hy).2, add_zero])
    rw [← hend] at *
    have hupd : ∀ v : K, (v = 0 ∨ v = 1) → ∀ i, Function.update c j v i = 0 ∨
        Function.update c j v i = 1 := by
      intro v hv i
      by_cases hij : i = j
      · subst hij; rw [Function.update_self]; exact hv
      · rw [Function.update_of_ne hij]; exact hc01 i
    by_cases hcase : finrank K Y' ≤ 2 * finrank K (Y'.map M0) +
        finrank K (Y'' ⊓ ⨅ i ∈ J, LinearMap.ker (G i) : Submodule K X)
    · refine ⟨Function.update c j 0, hupd 0 (Or.inl rfl), ?_⟩
      rw [hsum0, ← hend]; exact hcase
    · refine ⟨Function.update c j 1, hupd 1 (Or.inr rfl), ?_⟩
      rw [hsum1, ← hend]
      rw [inf_comm (a := Y')] at rnj
      have : Y'' = LinearMap.ker (G j) ⊓ Y' := by rw [hY'', inf_comm]
      rw [← this] at rnj
      omega

/-- **The claim in the proof of Lemma 3.4.** If the `G_i` commute pairwise and are idempotent on
`Y` (applied to vectors of `Y`) and have no common kernel in `Y`, some `0/1` combination
`M = Σ c_i G_i` has rank at least `dim Y / 2` on `Y`. -/
theorem half_rank_claim {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Module.End K X)
    (Y : Submodule K X) (hcomm : ∀ i j, ∀ y ∈ Y, G i (G j y) = G j (G i y))
    (hidem : ∀ i, ∀ y ∈ Y, G i (G i y) = G i y) (hker : ∀ y ∈ Y, (∀ i, G i y = 0) → y = 0) :
    ∃ c : ι → K, (∀ i, c i = 0 ∨ c i = 1) ∧
      finrank K Y ≤ 2 * finrank K (Y.map (∑ i, c i • G i)) := by
  obtain ⟨c, hc01, hc⟩ := claim_gen G Y hcomm hidem Finset.univ Y le_rfl
  refine ⟨c, hc01, ?_⟩
  have hbot : (Y ⊓ ⨅ i ∈ (Finset.univ : Finset ι), LinearMap.ker (G i) : Submodule K X) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hy
    rw [Submodule.mem_bot]
    exact hker y hy.1 (fun i => hy.2 i (Finset.mem_univ i))
  rw [hbot, finrank_bot, add_zero] at hc
  exact hc

end Claim

section S4

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

/-- `g` is Boolean-valued on the Boolean cube. -/
def IsBool (g : MvPolynomial Var K) : Prop :=
  ∀ x : Var → K, IsCube x → MvPolynomial.eval x g = 0 ∨ MvPolynomial.eval x g = 1

/-- The error map `F_P u = (P(T) G_i u)_i`, written with the products `P g_i`; on `Z` this is
the paper's map (`FP_apply_Z`). -/
def FP (T : Var → Module.End K V) {ι : Type} (g : ι → MvPolynomial Var K)
    (P : MvPolynomial Var K) : V →ₗ[K] (ι → V) :=
  LinearMap.pi (fun i => polyOp canonOrd T (P * g i))

/-- `R(P) = rank(F_P|Z)`. -/
def RR (T : Var → Module.End K V) (Z : Submodule K V) {ι : Type} (g : ι → MvPolynomial Var K)
    (P : MvPolynomial Var K) : ℕ :=
  finrank K (Z.map (FP T g P))

/-- On a vector with set-dependence through `deg P + deg g_i`, `F_P` is the paper's
`u ↦ (P(T) G_i u)_i`. -/
theorem FP_apply_Z {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u) {ι : Type}
    (g : ι → MvPolynomial Var K) (P : MvPolynomial Var K)
    (hd : ∀ i, P.totalDegree + (g i).totalDegree ≤ n) (i : ι) :
    FP T g P u i = polyOp canonOrd T P (polyOp canonOrd T (g i) u) :=
  (polyOp_mul_apply hu (hd i)).symm

private theorem wm__gh_jkivilin_536f7510_31 : True := trivial

theorem natCast_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) : ((n : K)) ^ p = n := by
  have h := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.pow_card (n : ZMod p))
  rw [map_pow, map_natCast] at h
  exact h

theorem eval_sum_smul_natCast {ι : Type} [Fintype ι] (c : ι → K) (hc : ∀ i, c i = 0 ∨ c i = 1)
    (g : ι → MvPolynomial Var K) (hg : ∀ i, IsBool (g i)) (x : Var → K) (hx : IsCube x) :
    ∃ n : ℕ, MvPolynomial.eval x (∑ i, c i • g i) = n := by
  have hterm : ∀ i, ∃ n : ℕ, c i * MvPolynomial.eval x (g i) = n := by
    intro i
    rcases hc i with h | h <;> rcases hg i x hx with h' | h' <;>
      [exact ⟨0, by simp [h]⟩; exact ⟨0, by simp [h]⟩; exact ⟨0, by simp [h, h']⟩;
       exact ⟨1, by simp [h, h']⟩]
  choose n hn using hterm
  refine ⟨∑ i, n i, ?_⟩
  rw [map_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.smul_eval, hn i]

theorem totalDegree_sum_smul_le {ι : Type} [Fintype ι] (c : ι → K)
    (g : ι → MvPolynomial Var K) {a : ℕ} (hg : ∀ i, (g i).totalDegree ≤ a) :
    (∑ i, c i • g i).totalDegree ≤ a :=
  MvPolynomial.totalDegree_finsetSum_le (fun i _ =>
    (MvPolynomial.totalDegree_smul_le _ _).trans (hg i))

theorem totalDegree_one_sub_pow_le (Q : MvPolynomial Var K) (k : ℕ) :
    (1 - Q ^ k).totalDegree ≤ k * Q.totalDegree := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le _
  · exact MvPolynomial.totalDegree_pow _ _

variable {T : Var → Module.End K V} {U : Submodule K V} {a D : ℕ}

/-- **Lemma 3.4 (rank reduction).** Let `g_1, …, g_s` be Boolean-valued on the cube with degree
at most `a`, and `deg P ≤ h`. If `h + (p + 1) a ≤ D` (the paper assumes `h + (p + 3) a ≤ D`),
some `Q = Σ c_i g_i` with `c_i ∈ {0,1}` satisfies
`R(P (1 − Q^{p−1})) ≤ (1 − 1/(2r)) R(P)`, with `r = dim Z / dim W`. -/
theorem lemma34 (p : ℕ) [Fact p.Prime] [CharP K p] (mg : MinGrowth T U a)
    (hU : ∀ u ∈ U, SetDepAt T D u) (haD : a ≤ D) {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial Var K) (hgB : ∀ i, IsBool (g i)) (hgd : ∀ i, (g i).totalDegree ≤ a)
    (P : MvPolynomial Var K) (h : ℕ) (hP : P.totalDegree ≤ h) (hD : h + (p + 1) * a ≤ D) :
    ∃ c : ι → K, (∀ i, c i = 0 ∨ c i = 1) ∧
      (RR T mg.Z g (P * (1 - (∑ i, c i • g i) ^ (p - 1))) : ℝ) ≤
        (1 - 1 / (2 * ((finrank K mg.Z : ℝ) / finrank K mg.W))) * RR T mg.Z g P := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpa : 3 * a ≤ (p + 1) * a := Nat.mul_le_mul_right _ (by omega)
  have hWU : ∀ w ∈ mg.W, SetDepAt T D w := fun w hw => hU w (mg.le hw)
  have hZ := mg.setDep_Z hU haD
  have hdPg : ∀ k, (P * g k).totalDegree ≤ h + a := fun k =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP (hgd k))
  -- the componentwise operators `G_i` on `V^s`
  let Gop : ι → Module.End K (ι → V) := fun i =>
    LinearMap.pi (fun k => (polyOp canonOrd T (g i)).comp (LinearMap.proj k))
  have hGop : ∀ i (y : ι → V) k, Gop i y k = polyOp canonOrd T (g i) (y k) := fun _ _ _ => rfl
  set Y : Submodule K (ι → V) := mg.W.map (FP T g P) with hY
  have hFPk : ∀ w k, FP T g P w k = polyOp canonOrd T (P * g k) w := fun _ _ => rfl
  -- two `G`'s on `F_P w`
  have hGG : ∀ i j k, ∀ w ∈ mg.W, polyOp canonOrd T (g i)
      (polyOp canonOrd T (g j) (polyOp canonOrd T (P * g k) w)) =
        polyOp canonOrd T (g i * (g j * (P * g k))) w := by
    intro i j k w hw
    rw [polyOp_mul_apply (hWU w hw) (by have := hgd j; have := hdPg k; omega),
      polyOp_mul_apply (hWU w hw)]
    have := hgd i
    have := (MvPolynomial.totalDegree_mul (g j) (P * g k)).trans
      (Nat.add_le_add (hgd j) (hdPg k))
    omega
  have hcomm : ∀ i j, ∀ y ∈ Y, Gop i (Gop j y) = Gop j (Gop i y) := by
    rintro i j _ ⟨w, hw, rfl⟩
    funext k
    simp only [hGop, hFPk]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_32
    rw [hGG i j k w hw, hGG j i k w hw,
      show g i * (g j * (P * g k)) = g j * (g i * (P * g k)) by ring]
  have hsq : ∀ i (f : MvPolynomial Var K), CubeEq (g i * (g i * f)) (g i * f) := by
    intro i f x hx
    simp only [map_mul]
    rcases hgB i x hx with h0 | h1
    · rw [h0]; ring
    · rw [h1]; ring
  have hidem : ∀ i, ∀ y ∈ Y, Gop i (Gop i y) = Gop i y := by
    rintro i _ ⟨w, hw, rfl⟩
    funext k
    simp only [hGop, hFPk]
    rw [hGG i i k w hw, polyOp_mul_apply (hWU w hw)]
    · apply polyOp_cube_eq (hWU w hw) _ _ (hsq i _)
      · have := (MvPolynomial.totalDegree_mul (g i) (g i * (P * g k))).trans
          (Nat.add_le_add (hgd i) ((MvPolynomial.totalDegree_mul (g i) (P * g k)).trans
            (Nat.add_le_add (hgd i) (hdPg k))))
        omega
      · have := (MvPolynomial.totalDegree_mul (g i) (P * g k)).trans
          (Nat.add_le_add (hgd i) (hdPg k))
        omega
    · have := hgd i; have := hdPg k; omega
  have hker : ∀ y ∈ Y, (∀ i, Gop i y = 0) → y = 0 := by
    rintro _ ⟨w, hw, rfl⟩ h0
    funext k
    have e : FP T g P w k = Gop k (FP T g P w) k := by
      rw [hGop, hFPk, polyOp_mul_apply (hWU w hw) (by have := hgd k; have := hdPg k; omega)]
      symm
      apply polyOp_cube_eq (hWU w hw) _ (by have := hdPg k; omega)
      · intro x hx
        have := hsq k P x hx
        simp only [map_mul] at this ⊢
        linear_combination this
      · have := (MvPolynomial.totalDegree_mul (g k) (P * g k)).trans
          (Nat.add_le_add (hgd k) (hdPg k))
        omega
    rw [e, h0 k]
  obtain ⟨c, hc01, hc⟩ := half_rank_claim Gop Y hcomm hidem hker
  refine ⟨c, hc01, ?_⟩
  set Q : MvPolynomial Var K := ∑ i, c i • g i with hQ
  have hQd : Q.totalDegree ≤ a := totalDegree_sum_smul_le c g hgd
  set Mc : Module.End K (ι → V) := ∑ i, c i • Gop i with hMc
  set QW : Submodule K V := mg.W.map (polyOp canonOrd T Q) with hQW
  have hQWZ : QW ≤ mg.Z := by
    rintro _ ⟨w, hw, rfl⟩
    exact polyOp_mem_wspan T hw hQd
  -- `F_P Q(T) W = M Y`
  have hFQ : ∀ w ∈ mg.W, FP T g P (polyOp canonOrd T Q w) = Mc (FP T g P w) := by
    intro w hw
    funext k
    rw [hFPk, polyOp_mul_apply (hWU w hw) (by have := hdPg k; omega), hMc, LinearMap.sum_apply,
      Finset.sum_apply]
    have : ∀ i, (c i • Gop i) (FP T g P w) k = polyOp canonOrd T (c i • (g i * (P * g k))) w := by
      intro i
      rw [LinearMap.smul_apply, Pi.smul_apply, hGop, hFPk, polyOp_smul, LinearMap.smul_apply,
        polyOp_mul_apply (hWU w hw) (by have := hgd i; have := hdPg k; omega)]
    simp_rw [this]
    rw [← LinearMap.sum_apply, ← polyOp_sum, hQ]
    congr 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm, mul_comm]
  have hmapeq : QW.map (FP T g P) = Y.map Mc := by
    ext v
    simp only [Submodule.mem_map, hQW, hY]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, (hFQ w hw).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, hFQ w hw⟩
  -- Lemma 3.3 for `F_P`
  have h33 := lemma33 mg hU haD (fun k => P * g k) (fun k => by have := hdPg k; omega)
  -- the kernel grows
  set P' : MvPolynomial Var K := P * (1 - Q ^ (p - 1)) with hP'
  have hd1 : (1 - Q ^ (p - 1)).totalDegree ≤ (p - 1) * a :=
    (totalDegree_one_sub_pow_le Q (p - 1)).trans (Nat.mul_le_mul_left _ hQd)
  have hpa' : (p - 1) * a + a = p * a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hpa'' : p * a + a = (p + 1) * a := by ring
  have hker1 : (mg.Z ⊓ LinearMap.ker (FP T g P) : Submodule K V) ≤ LinearMap.ker (FP T g P') := by
    intro z hzk
    obtain ⟨hz, hz0⟩ := Submodule.mem_inf.1 hzk
    rw [LinearMap.mem_ker] at hz0 ⊢
    funext k
    have e : P' * g k = (1 - Q ^ (p - 1)) * (P * g k) := by rw [hP']; ring
    show polyOp canonOrd T (P' * g k) z = 0
    rw [e, ← polyOp_mul_apply (hZ z hz) (by have := hdPg k; omega)]
    have : polyOp canonOrd T (P * g k) z = 0 := congrFun hz0 k
    rw [this, map_zero]
  have hker2 : QW ≤ LinearMap.ker (FP T g P') := by
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearMap.mem_ker]
    funext k
    show polyOp canonOrd T (P' * g k) (polyOp canonOrd T Q w) = 0
    have hdP' : P'.totalDegree ≤ h + (p - 1) * a :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP hd1)
    have hdP'g : (P' * g k).totalDegree ≤ h + (p - 1) * a + a :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdP' (hgd k))
    rw [polyOp_mul_apply (hWU w hw) (by omega)]
    apply polyOp_eq_zero_of_cube (hWU w hw)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · intro x hx
      obtain ⟨n, hn⟩ := eval_sum_smul_natCast c hc01 g hgB x hx
      have hn' : MvPolynomial.eval x Q = n := by rw [hQ]; exact hn
      rw [hP', map_mul, map_mul, map_mul, map_sub, map_one, map_pow, hn']
      have hferm : ((n : K)) ^ (p - 1) * n = n := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), natCast_pow_char p n]
      linear_combination (-(MvPolynomial.eval x P * MvPolynomial.eval x (g k))) * hferm
  have hle : ((mg.Z ⊓ LinearMap.ker (FP T g P) : Submodule K V) ⊔ QW) ≤
      (mg.Z ⊓ LinearMap.ker (FP T g P') : Submodule K V) :=
    sup_le (le_inf inf_le_left hker1) (le_inf hQWZ hker2)
  have hd_le := Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (mg.Z ⊓ LinearMap.ker (FP T g P) : Submodule K V) QW
  have hinf : ((mg.Z ⊓ LinearMap.ker (FP T g P) : Submodule K V) ⊓ QW) =
      (QW ⊓ LinearMap.ker (FP T g P) : Submodule K V) := by
    rw [inf_comm, ← inf_assoc, inf_eq_left.2 hQWZ]
  rw [hinf] at hsup
  have rnQ := finrank_map_add_inf_ker (FP T g P) QW
  have rnZ := finrank_map_add_inf_ker (FP T g P) mg.Z
  have rnZ' := finrank_map_add_inf_ker (FP T g P') mg.Z
  rw [hmapeq] at rnQ
  -- `R(P') + dim F_P Q(T) W ≤ R(P)`
  have hstep : RR T mg.Z g P' + finrank K (Y.map Mc) ≤ RR T mg.Z g P := by
    unfold RR; omega
  have hW0 : (0 : ℝ) < finrank K mg.W := by exact_mod_cast mg.finrank_W_pos
  have hZ0 : (0 : ℝ) < finrank K mg.Z := by
    exact_mod_cast lt_of_lt_of_le mg.finrank_W_pos mg.finrank_W_le
  have hstepR : (RR T mg.Z g P' : ℝ) + finrank K (Y.map Mc) ≤ RR T mg.Z g P := by
    exact_mod_cast hstep
  have hcR : (finrank K Y : ℝ) ≤ 2 * finrank K (Y.map Mc) := by exact_mod_cast hc
  have h33R : (finrank K mg.W : ℝ) * RR T mg.Z g P ≤ finrank K mg.Z * finrank K Y := by
    have := h33
    unfold RR
    exact_mod_cast this
  have key : (1 - 1 / (2 * ((finrank K mg.Z : ℝ) / finrank K mg.W))) * RR T mg.Z g P =
      RR T mg.Z g P - (finrank K mg.W : ℝ) * RR T mg.Z g P / (2 * finrank K mg.Z) := by
    field_simp
  rw [key]
  have : (finrank K mg.W : ℝ) * RR T mg.Z g P / (2 * finrank K mg.Z) ≤ finrank K (Y.map Mc) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end S4

end SP363
namespace SP363

open SP362 Fm

/-! ## S5 (part 1). Subformulas, and the polynomial `B_A` of a formula for a given disjunction
rule `Φ` -/

namespace Fm

variable {p : ℕ} {α : Type}

/-- Induction over formulas, with the hypothesis for every child of a gate. -/
theorem induct {P : Fm p α → Prop} (hvar : ∀ a, P (var a)) (hneg : ∀ A, P A → P (neg A))
    (hdisj : ∀ l, (∀ x ∈ l, P x) → P (disj l)) (hmod : ∀ j l, (∀ x ∈ l, P x) → P (mod j l)) :
    ∀ X, P X
  | var a => hvar a
  | neg A => hneg A (induct hvar hneg hdisj hmod A)
  | disj l => hdisj l (fun x _ => induct hvar hneg hdisj hmod x)
  | mod j l => hmod j l (fun x _ => induct hvar hneg hdisj hmod x)

/-- All subformula occurrences, the formula itself included. -/
def subs : Fm p α → List (Fm p α)
  | var a => [var a]
  | neg A => neg A :: subs A
  | disj l => disj l :: (l.map subs).flatten
  | mod j l => mod j l :: (l.map subs).flatten

/-- The children lists of all disjunction nodes. -/
def dkids : Fm p α → List (List (Fm p α))
  | var _ => []
  | neg A => dkids A
  | disj l => l :: (l.map dkids).flatten
  | mod _ l => (l.map dkids).flatten

private theorem wm__gh_jkivilin_536f7510_32 : True := trivial

theorem mem_subs_self (X : Fm p α) : X ∈ subs X := by
  cases X <;> simp [subs]

theorem subs_neg (A : Fm p α) : subs (neg A) = neg A :: subs A := by simp [subs]
theorem subs_disj (l : List (Fm p α)) : subs (disj l) = disj l :: (l.map subs).flatten := by
  simp [subs]
theorem subs_mod (j : ZMod p) (l : List (Fm p α)) :
    subs (mod j l) = mod j l :: (l.map subs).flatten := by simp [subs]
theorem dkids_neg (A : Fm p α) : dkids (neg A) = dkids A := by simp [dkids]
theorem dkids_disj (l : List (Fm p α)) : dkids (disj l) = l :: (l.map dkids).flatten := by
  simp [dkids]
theorem dkids_mod (j : ZMod p) (l : List (Fm p α)) :
    dkids (mod j l) = (l.map dkids).flatten := by simp [dkids]
theorem dkids_var (a : α) : dkids (var a : Fm p α) = [] := by simp [dkids]
theorem size_neg (A : Fm p α) : size (neg A) = 1 + size A := by simp [size]
theorem size_disj (l : List (Fm p α)) : size (disj l) = 1 + (l.map size).sum := by simp [size]
theorem size_mod (j : ZMod p) (l : List (Fm p α)) : size (mod j l) = 1 + (l.map size).sum := by
  simp [size]
theorem depth_neg (A : Fm p α) : depth (neg A) = depth A := by simp [depth]
theorem depth_disj (l : List (Fm p α)) : depth (disj l) = 1 + (l.map depth).foldr max 0 := by
  simp [depth]
theorem depth_mod (j : ZMod p) (l : List (Fm p α)) :
    depth (mod j l) = 1 + (l.map depth).foldr max 0 := by simp [depth]

theorem le_foldr_max {l : List ℕ} {n : ℕ} (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons m l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {n : ℕ} (h : ∀ m ∈ l, m ≤ n) : l.foldr max 0 ≤ n := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.foldr_cons]
    exact max_le (h m (by simp)) (ih (fun k hk => h k (by simp [hk])))

theorem depth_child_disj {l : List (Fm p α)} {x : Fm p α} (hx : x ∈ l) :
    depth x + 1 ≤ depth (disj l) := by
  rw [depth_disj]
  have := le_foldr_max (List.mem_map_of_mem (f := depth) hx)
  omega

theorem depth_child_mod {j : ZMod p} {l : List (Fm p α)} {x : Fm p α} (hx : x ∈ l) :
    depth x + 1 ≤ depth (mod j l) := by
  rw [depth_mod]
  have := le_foldr_max (List.mem_map_of_mem (f := depth) hx)
  omega

/-- Every subformula is at most as deep as the formula. -/
theorem depth_subs : ∀ X : Fm p α, ∀ Y ∈ subs X, depth Y ≤ depth X := by
  intro X
  induction X using Fm.induct with
  | hvar a => intro Y hY; simp [subs] at hY; subst hY; rfl
  | hneg A ih =>
    intro Y hY
    rw [subs_neg, List.mem_cons] at hY
    rcases hY with rfl | hY
    · rfl
    · rw [depth_neg]; exact ih Y hY
  | hdisj l ih =>
    intro Y hY
    rw [subs_disj, List.mem_cons] at hY
    rcases hY with rfl | hY
    · rfl
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_33
    · simp only [List.mem_flatten, List.mem_map] at hY
      obtain ⟨_, ⟨x, hx, rfl⟩, hY⟩ := hY
      have := depth_child_disj hx
      have := ih x hx Y hY
      omega
  | hmod j l ih =>
    intro Y hY
    rw [subs_mod, List.mem_cons] at hY
    rcases hY with rfl | hY
    · rfl
    · simp only [List.mem_flatten, List.mem_map] at hY
      obtain ⟨_, ⟨x, hx, rfl⟩, hY⟩ := hY
      have := depth_child_mod (j := j) hx
      have := ih x hx Y hY
      omega

/-- Each child of a disjunction node is shallower than the formula. -/
theorem depth_dkids : ∀ X : Fm p α, ∀ l ∈ dkids X, ∀ x ∈ l, depth x + 1 ≤ depth X := by
  intro X
  induction X using Fm.induct with
  | hvar a => intro l hl; simp [dkids] at hl
  | hneg A ih => intro l hl x hx; rw [dkids_neg] at hl; rw [depth_neg]; exact ih l hl x hx
  | hdisj l' ih =>
    intro l hl x hx
    rw [dkids_disj, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact depth_child_disj hx
    · simp only [List.mem_flatten, List.mem_map] at hl
      obtain ⟨_, ⟨y, hy, rfl⟩, hl⟩ := hl
      have := depth_child_disj hy
      have := ih y hy l hl x hx
      omega
  | hmod j l' ih =>
    intro l hl x hx
    rw [dkids_mod] at hl
    simp only [List.mem_flatten, List.mem_map] at hl
    obtain ⟨_, ⟨y, hy, rfl⟩, hl⟩ := hl
    have := depth_child_mod (j := j) hy
    have := ih y hy l hl x hx
    omega

private theorem wm__gh_jkivilin_536f7510_33 : True := trivial

theorem sum_le_sum_map {β : Type} {l : List β} {f g : β → ℕ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h b (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- There are at most as many disjunction nodes as nodes. -/
theorem length_dkids_le : ∀ X : Fm p α, (dkids X).length ≤ size X := by
  intro X
  induction X using Fm.induct with
  | hvar a => simp [dkids]
  | hneg A ih => rw [dkids_neg, size_neg]; omega
  | hdisj l ih =>
    rw [dkids_disj, size_disj, List.length_cons, List.length_flatten, List.map_map]
    have := sum_le_sum_map (f := List.length ∘ dkids) (g := size) (fun x hx => ih x hx)
    omega
  | hmod j l ih =>
    rw [dkids_mod, size_mod, List.length_flatten, List.map_map]
    have := sum_le_sum_map (f := List.length ∘ dkids) (g := size) (fun x hx => ih x hx)
    omega

end Fm

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S5 (part 2). The polynomial `B_A` of each formula (Section 3.3), for a disjunction rule `Φ`

`Φ G` is the polynomial of a disjunction whose children have the set of polynomials `G`. A
fresh variable gets `0`, an input variable `x_i`. -/

section Bpoly

open Classical

variable {K : Type} [Field K] {Var Fr : Type} {p : ℕ} [CharP K p]

/-- `B_A`: `B_{x_i} = x_i`, `B_{fresh} = 0`, `B_{¬A} = 1 − B_A`,
`B_{MOD_{p,j}(A_1,…,A_s)} = 1 − (Σ B_{A_i} − j)^{p−1}`, `B_{⋁ A_i} = Φ {B_{A_i}}`. -/
def Bpoly (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K) :
    Fm p (Var ⊕ Fr) → MvPolynomial Var K
  | Fm.var (Sum.inl i) => MvPolynomial.X i
  | Fm.var (Sum.inr _) => 0
  | Fm.neg A => 1 - Bpoly Φ A
  | Fm.disj l => Φ (l.map (Bpoly Φ)).toFinset
  | Fm.mod j l => 1 - ((l.map (Bpoly Φ)).sum -
      MvPolynomial.C (ZMod.castHom (dvd_refl p) K j)) ^ (p - 1)

variable (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K)

/-- The set of polynomials of the children. -/
def Bset (l : List (Fm p (Var ⊕ Fr))) : Finset (MvPolynomial Var K) := (l.map (Bpoly Φ)).toFinset

theorem B_inl (i : Var) : Bpoly Φ (var (Sum.inl i) : Fm p (Var ⊕ Fr)) = MvPolynomial.X i := by
  simp [Bpoly]
theorem B_inr (f : Fr) : Bpoly Φ (var (Sum.inr f) : Fm p (Var ⊕ Fr)) = 0 := by simp [Bpoly]
theorem B_neg (A : Fm p (Var ⊕ Fr)) : Bpoly Φ (neg A) = 1 - Bpoly Φ A := by simp [Bpoly]
theorem B_disj (l : List (Fm p (Var ⊕ Fr))) : Bpoly Φ (disj l) = Φ (Bset Φ l) := by
  simp [Bpoly, Bset]
theorem B_mod (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) :
    Bpoly Φ (mod j l) = 1 - ((l.map (Bpoly Φ)).sum -
      MvPolynomial.C (ZMod.castHom (dvd_refl p) K j)) ^ (p - 1) := by simp [Bpoly]

theorem mem_Bset {l : List (Fm p (Var ⊕ Fr))} {g : MvPolynomial Var K} :
    g ∈ Bset Φ l ↔ ∃ x ∈ l, Bpoly Φ x = g := by
  simp [Bset]

theorem Bset_single (X : Fm p (Var ⊕ Fr)) : Bset Φ [X] = {Bpoly Φ X} := by
  simp [Bset]

variable {Φ}

/-- `B` respects the identifications of Section 2.2 when `Φ {g} = g`. -/
theorem Bpoly_eqv (hΦ : ∀ g, Φ {g} = g) {X Y : Fm p (Var ⊕ Fr)} (h : Eqv X Y) :
    Bpoly Φ X = Bpoly Φ Y := by
  induction h with
  | refl X => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | negc _ ih => rw [B_neg, B_neg, ih]
  | disjc l l' f g hf hg ihf ihg =>
    rw [B_disj, B_disj]
    congr 1
    ext b
    rw [mem_Bset, mem_Bset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨_, List.getElem_mem _, (ihf ⟨i, hi⟩).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact ⟨_, List.getElem_mem _, ihg ⟨i, hi⟩⟩
  | modc j l l' e h ih =>
    rw [B_mod, B_mod, sum_map_of_equiv e (Bpoly Φ) ih]
  | single X => rw [B_disj, Bset_single, hΦ]

/-- The polynomials of all subformulas. -/
def bsub (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K) (X : Fm p (Var ⊕ Fr)) :
    Set (MvPolynomial Var K) :=
  {g | ∃ Y ∈ subs X, Bpoly Φ Y = g}

/-- The children-polynomial sets of the disjunction nodes with at least two distinct
children polynomials. -/
def nsub (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K) (X : Fm p (Var ⊕ Fr)) :
    Set (Finset (MvPolynomial Var K)) :=
  {G | ∃ l ∈ dkids X, Bset Φ l = G ∧ 2 ≤ G.card}

theorem mem_bsub_neg {A : Fm p (Var ⊕ Fr)} {g : MvPolynomial Var K} :
    g ∈ bsub Φ (neg A) ↔ g = Bpoly Φ (neg A) ∨ g ∈ bsub Φ A := by
  simp only [bsub, Set.mem_setOf_eq, subs_neg, List.mem_cons]
  constructor
  · rintro ⟨Y, rfl | hY, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Y, hY, rfl⟩
  · rintro (rfl | ⟨Y, hY, rfl⟩)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨Y, Or.inr hY, rfl⟩

theorem mem_bsub_gate {Z : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (hZ : subs Z = Z :: (l.map subs).flatten) {g : MvPolynomial Var K} :
    g ∈ bsub Φ Z ↔ g = Bpoly Φ Z ∨ ∃ x ∈ l, g ∈ bsub Φ x := by
  simp only [bsub, Set.mem_setOf_eq, hZ, List.mem_cons, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨Y, rfl | ⟨_, ⟨x, hx, rfl⟩, hY⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, Y, hY, rfl⟩
  · rintro (rfl | ⟨x, hx, Y, hY, rfl⟩)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨Y, Or.inr ⟨_, ⟨x, hx, rfl⟩, hY⟩, rfl⟩

theorem mem_nsub_neg {A : Fm p (Var ⊕ Fr)} {G : Finset (MvPolynomial Var K)} :
    G ∈ nsub Φ (neg A) ↔ G ∈ nsub Φ A := by
  simp only [nsub, Set.mem_setOf_eq, dkids_neg]

theorem mem_nsub_disj {l : List (Fm p (Var ⊕ Fr))} {G : Finset (MvPolynomial Var K)} :
    G ∈ nsub Φ (disj l) ↔ (Bset Φ l = G ∧ 2 ≤ G.card) ∨ ∃ x ∈ l, G ∈ nsub Φ x := by
  simp only [nsub, Set.mem_setOf_eq, dkids_disj, List.mem_cons, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨l', rfl | ⟨_, ⟨x, hx, rfl⟩, hl'⟩, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨x, hx, l', hl', h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨x, hx, l', hl', h1, h2⟩)
    · exact ⟨l, Or.inl rfl, h1, h2⟩
    · exact ⟨l', Or.inr ⟨_, ⟨x, hx, rfl⟩, hl'⟩, h1, h2⟩

theorem mem_nsub_mod {j : ZMod p} {l : List (Fm p (Var ⊕ Fr))} {G : Finset (MvPolynomial Var K)} :
    G ∈ nsub Φ (mod j l) ↔ ∃ x ∈ l, G ∈ nsub Φ x := by
  simp only [nsub, Set.mem_setOf_eq, dkids_mod, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨l', ⟨_, ⟨x, hx, rfl⟩, hl'⟩, h1, h2⟩
    exact ⟨x, hx, l', hl', h1, h2⟩
  · rintro ⟨x, hx, l', hl', h1, h2⟩
    exact ⟨l', ⟨_, ⟨x, hx, rfl⟩, hl'⟩, h1, h2⟩

theorem B_mem_bsub (X : Fm p (Var ⊕ Fr)) : Bpoly Φ X ∈ bsub Φ X :=
  ⟨X, mem_subs_self X, rfl⟩

theorem bsub_child_disj {l : List (Fm p (Var ⊕ Fr))} {x : Fm p (Var ⊕ Fr)} (hx : x ∈ l) :
    bsub Φ x ⊆ bsub Φ (disj l) :=
  fun _ hg => (mem_bsub_gate (subs_disj l)).2 (Or.inr ⟨x, hx, hg⟩)

theorem bsub_child_mod {j : ZMod p} {l : List (Fm p (Var ⊕ Fr))} {x : Fm p (Var ⊕ Fr)}
    (hx : x ∈ l) : bsub Φ x ⊆ bsub Φ (mod j l) :=
  fun _ hg => (mem_bsub_gate (subs_mod j l)).2 (Or.inr ⟨x, hx, hg⟩)

theorem bsub_child_neg (A : Fm p (Var ⊕ Fr)) : bsub Φ A ⊆ bsub Φ (neg A) :=
  fun _ hg => mem_bsub_neg.2 (Or.inr hg)

theorem nsub_child_disj {l : List (Fm p (Var ⊕ Fr))} {x : Fm p (Var ⊕ Fr)} (hx : x ∈ l) :
    nsub Φ x ⊆ nsub Φ (disj l) :=
  fun _ hG => mem_nsub_disj.2 (Or.inr ⟨x, hx, hG⟩)

theorem nsub_child_mod {j : ZMod p} {l : List (Fm p (Var ⊕ Fr))} {x : Fm p (Var ⊕ Fr)}
    (hx : x ∈ l) : nsub Φ x ⊆ nsub Φ (mod j l) :=
  fun _ hG => mem_nsub_mod.2 ⟨x, hx, hG⟩

/-- The sets `bsub` and `nsub` respect the identifications of Section 2.2. -/
theorem sub_eqv (hΦ : ∀ g, Φ {g} = g) {X Y : Fm p (Var ⊕ Fr)} (h : Eqv X Y) :
    bsub Φ X = bsub Φ Y ∧ nsub Φ X = nsub Φ Y := by
  induction h with
  | refl X => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
  | @negc X Y hXY ih =>
    refine ⟨?_, ?_⟩
    · ext g
      rw [mem_bsub_neg, mem_bsub_neg, ih.1, B_neg, B_neg, Bpoly_eqv hΦ hXY]
    · ext G
      rw [mem_nsub_neg, mem_nsub_neg, ih.2]
  | disjc l l' f g hf hg ihf ihg =>
    have hB : Bpoly Φ (disj l) = Bpoly Φ (disj l') := Bpoly_eqv hΦ (Eqv.disjc l l' f g hf hg)
    have hBs : Bset Φ l = Bset Φ l' := by
      ext b
      rw [mem_Bset, mem_Bset]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, (Bpoly_eqv hΦ (hf ⟨i, hi⟩)).symm⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        exact ⟨_, List.getElem_mem _, Bpoly_eqv hΦ (hg ⟨i, hi⟩)⟩
    refine ⟨?_, ?_⟩
    · ext b
      rw [mem_bsub_gate (subs_disj l), mem_bsub_gate (subs_disj l'), hB]
      apply or_congr_right
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_34
      constructor
      · rintro ⟨x, hx, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, (ihf ⟨i, hi⟩).1 ▸ hb⟩
      · rintro ⟨y, hy, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        exact ⟨_, List.getElem_mem _, (ihg ⟨i, hi⟩).1.symm ▸ hb⟩
    · ext G
      rw [mem_nsub_disj, mem_nsub_disj, hBs]
      apply or_congr_right
      constructor
      · rintro ⟨x, hx, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, (ihf ⟨i, hi⟩).2 ▸ hb⟩
      · rintro ⟨y, hy, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        exact ⟨_, List.getElem_mem _, (ihg ⟨i, hi⟩).2.symm ▸ hb⟩
  | modc j l l' e h ih =>
    have hB : Bpoly Φ (mod j l) = Bpoly Φ (mod j l') := Bpoly_eqv hΦ (Eqv.modc j l l' e h)
    refine ⟨?_, ?_⟩
    · ext b
      rw [mem_bsub_gate (subs_mod j l), mem_bsub_gate (subs_mod j l'), hB]
      apply or_congr_right
      constructor
      · rintro ⟨x, hx, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, (ih ⟨i, hi⟩).1 ▸ hb⟩
      · rintro ⟨y, hy, hb⟩
        obtain ⟨i', rfl⟩ := List.mem_iff_get.1 hy
        obtain ⟨k, rfl⟩ := e.surjective i'
        refine ⟨l[k], List.getElem_mem _, ?_⟩
        rw [(ih k).1]; simpa using hb
    · ext G
      rw [mem_nsub_mod, mem_nsub_mod]
      constructor
      · rintro ⟨x, hx, hb⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, (ih ⟨i, hi⟩).2 ▸ hb⟩
      · rintro ⟨y, hy, hb⟩
        obtain ⟨i', rfl⟩ := List.mem_iff_get.1 hy
        obtain ⟨k, rfl⟩ := e.surjective i'
        refine ⟨l[k], List.getElem_mem _, ?_⟩
        rw [(ih k).2]; simpa using hb
  | single X =>
    refine ⟨?_, ?_⟩
    · ext b
      rw [mem_bsub_gate (subs_disj [X])]
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · rintro (rfl | hb)
        · rw [B_disj, Bset_single, hΦ]; exact B_mem_bsub X
        · exact hb
      · exact fun hb => Or.inr hb
    · ext G
      rw [mem_nsub_disj, Bset_single]
      simp only [List.mem_singleton, exists_eq_left]
      constructor
      · rintro (⟨rfl, h⟩ | h)
        · simp at h
        · exact h
      · exact fun h => Or.inr h

/-- A view of a formula as a disjunction: its children's polynomials are polynomials of its
subformulas, and a non-trivial children set is a children set of one of its own nodes. -/
theorem view_sub (hΦ : ∀ g, Φ {g} = g) {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (h : Eqv X (disj l)) :
    (∀ x ∈ l, bsub Φ x ⊆ bsub Φ X ∧ nsub Φ x ⊆ nsub Φ X) ∧
      (2 ≤ (Bset Φ l).card → Bset Φ l ∈ nsub Φ X) := by
  obtain ⟨hb, hn⟩ := sub_eqv hΦ h
  refine ⟨fun x hx => ⟨hb ▸ bsub_child_disj hx, hn ▸ nsub_child_disj hx⟩, fun h2 => ?_⟩
  rw [hn]
  exact mem_nsub_disj.2 (Or.inl ⟨rfl, h2⟩)

end Bpoly

end SP363
namespace SP363

open SP362 Module

/-! ## S5 (part 3). The disjunction rule `Φ` of (3.3), the parameters (3.2), and `ξ` -/

section Phi

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

private theorem wm__gh_jkivilin_536f7510_34 : True := trivial

theorem castHom_pow_pred (p : ℕ) [Fact p.Prime] [CharP K p] (w : ZMod p) :
    (ZMod.castHom (dvd_refl p) K w) ^ (p - 1) = 0 ∨
      (ZMod.castHom (dvd_refl p) K w) ^ (p - 1) = 1 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [← map_pow]
  by_cases hw : w = 0
  · left; rw [hw, zero_pow (by omega), map_zero]
  · right; rw [ZMod.pow_card_sub_one_eq_one hw, map_one]

theorem natCast_pow_pred (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    (n : K) ^ (p - 1) = 0 ∨ (n : K) ^ (p - 1) = 1 := by
  have := castHom_pow_pred (K := K) p (n : ZMod p)
  rwa [map_natCast] at this

theorem IsBool.one_sub {f : MvPolynomial Var K} (h : IsBool f) : IsBool (1 - f) := by
  intro x hx; rcases h x hx with h | h <;> simp [h]

theorem IsBool.mul {f g : MvPolynomial Var K} (hf : IsBool f) (hg : IsBool g) :
    IsBool (f * g) := by
  intro x hx; rcases hf x hx with h | h <;> rcases hg x hx with h' | h' <;> simp [h, h']

theorem isBool_X (i : Var) : IsBool (MvPolynomial.X i : MvPolynomial Var K) :=
  fun x hx => by simpa using hx i

theorem isBool_zero : IsBool (0 : MvPolynomial Var K) := fun x _ => by simp

theorem isBool_one : IsBool (1 : MvPolynomial Var K) := fun x _ => by simp

/-- `1 − Q^{p−1}` is Boolean when `Q = Σ c_i g_i` with `0/1` coefficients and Boolean `g_i`. -/
theorem isBool_one_sub_pow (p : ℕ) [Fact p.Prime] [CharP K p] {ι : Type} [Fintype ι]
    (c : ι → K) (hc : ∀ i, c i = 0 ∨ c i = 1) (g : ι → MvPolynomial Var K)
    (hg : ∀ i, IsBool (g i)) : IsBool (1 - (∑ i, c i • g i) ^ (p - 1)) := by
  intro x hx
  obtain ⟨n, hn⟩ := eval_sum_smul_natCast c hc g hg x hx
  rw [map_sub, map_one, map_pow, hn]
  rcases natCast_pow_pred (K := K) p n with h | h <;> simp [h]

variable (p : ℕ) {T : Var → Module.End K V} {U : Submodule K V} {a : ℕ} (mg : MinGrowth T U a)

/-- The contraction factor `1 − 1/(2r)` of (3.1), `r = dim Z / dim W`. -/
def rfac : ℝ := 1 - 1 / (2 * ((finrank K mg.Z : ℝ) / finrank K mg.W))

/-- Coefficients as provided by Lemma 3.4 for the polynomials of `G` and the current `P`. -/
def goodC (G : Finset (MvPolynomial Var K)) (P : MvPolynomial Var K) (c : G → K) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1) ∧
    (RR T mg.Z (fun i : G => (i : MvPolynomial Var K))
        (P * (1 - (∑ i, c i • (i : MvPolynomial Var K)) ^ (p - 1))) : ℝ) ≤
      rfac mg * RR T mg.Z (fun i : G => (i : MvPolynomial Var K)) P

open Classical in
/-- A choice of the coefficients of Lemma 3.4 (all zero if none exist). -/
def chooseC (G : Finset (MvPolynomial Var K)) (P : MvPolynomial Var K) : G → K :=
  if h : ∃ c, goodC p mg G P c then Classical.choose h else 0

/-- `Q = Σ c_i g_i`. -/
def Qk (G : Finset (MvPolynomial Var K)) (P : MvPolynomial Var K) : MvPolynomial Var K :=
  ∑ i : G, chooseC p mg G P i • (i : MvPolynomial Var K)

/-- `P_0 = 1`, `P_{k+1} = P_k (1 − Q_{k+1}^{p−1})` as in (3.3). -/
def Pseq (G : Finset (MvPolynomial Var K)) : ℕ → MvPolynomial Var K
  | 0 => 1
  | k + 1 => Pseq G k * (1 - Qk p mg G (Pseq G k) ^ (p - 1))

/-- The polynomial of a disjunction whose children have the polynomials `G`: `1 − P_A` of
(3.3) after `t` rounds; a single child's own polynomial, `0` for no child. -/
def Phi (t : ℕ) (G : Finset (MvPolynomial Var K)) : MvPolynomial Var K :=
  if G.card ≤ 1 then ∑ g ∈ G, g else 1 - Pseq p mg G t

/-- The multipliers `V_i` of (3.4). -/
def Vc (t : ℕ) (G : Finset (MvPolynomial Var K)) (i : G) : MvPolynomial Var K :=
  if G.card ≤ 1 then 1 else
    ∑ k ∈ Finset.range t, chooseC p mg G (Pseq p mg G k) i •
      (Pseq p mg G k * Qk p mg G (Pseq p mg G k) ^ (p - 2))

theorem chooseC_01 (G : Finset (MvPolynomial Var K)) (P : MvPolynomial Var K) (i : G) :
    chooseC p mg G P i = 0 ∨ chooseC p mg G P i = 1 := by
  classical
  unfold chooseC
  split_ifs with h
  · exact (Classical.choose_spec h).1 i
  · simp

theorem chooseC_good {G : Finset (MvPolynomial Var K)} {P : MvPolynomial Var K}
    (h : ∃ c, goodC p mg G P c) : goodC p mg G P (chooseC p mg G P) := by
  classical
  unfold chooseC
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem Phi_single (t : ℕ) (g : MvPolynomial Var K) : Phi p mg t {g} = g := by
  simp [Phi]

theorem one_sub_Phi {t : ℕ} {G : Finset (MvPolynomial Var K)} (h : 2 ≤ G.card) :
    1 - Phi p mg t G = Pseq p mg G t := by
  have : ¬ G.card ≤ 1 := by omega
  simp [Phi, this]

/-- The telescoping identity behind (3.4): `1 − P_t = Σ_i V_i g_i`. -/
theorem one_sub_Pseq (hp : 2 ≤ p) (G : Finset (MvPolynomial Var K)) (t : ℕ) :
    1 - Pseq p mg G t = ∑ i : G, (∑ k ∈ Finset.range t, chooseC p mg G (Pseq p mg G k) i •
      (Pseq p mg G k * Qk p mg G (Pseq p mg G k) ^ (p - 2))) * (i : MvPolynomial Var K) := by
  induction t with
  | zero => simp [Pseq]
  | succ t ih =>
    have hQ : Qk p mg G (Pseq p mg G t) ^ (p - 1) =
        Qk p mg G (Pseq p mg G t) ^ (p - 2) * Qk p mg G (Pseq p mg G t) := by
      rw [← pow_succ]; congr 1; omega
    have hsplit : 1 - Pseq p mg G (t + 1) = (1 - Pseq p mg G t) +
        Pseq p mg G t * Qk p mg G (Pseq p mg G t) ^ (p - 1) := by
      simp only [Pseq]; ring
    have hA : ∀ A : MvPolynomial Var K, A * Qk p mg G (Pseq p mg G t) =
        ∑ i : G, chooseC p mg G (Pseq p mg G t) i • A * (i : MvPolynomial Var K) := by
      intro A
      rw [Qk, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul_comm, smul_mul_assoc]
    rw [hsplit, ih, hQ, ← mul_assoc, hA]
    simp only [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]

/-- (3.4), second part: `B_A = Σ_i V_i B_{A_i}` as polynomials. -/
theorem Phi_eq_sum (hp : 2 ≤ p) (t : ℕ) (G : Finset (MvPolynomial Var K)) :
    Phi p mg t G = ∑ i : G, Vc p mg t G i * (i : MvPolynomial Var K) := by
  unfold Phi Vc
  split_ifs with h
  · simp only [one_mul]
    exact (Finset.sum_coe_sort G id).symm
  · rw [one_sub_Pseq p mg hp]

theorem deg_Qk {G : Finset (MvPolynomial Var K)} {m : ℕ} (hm : ∀ g ∈ G, g.totalDegree ≤ m)
    (P : MvPolynomial Var K) : (Qk p mg G P).totalDegree ≤ m :=
  totalDegree_sum_smul_le _ _ (fun i => hm i.1 i.2)

theorem deg_Pseq {G : Finset (MvPolynomial Var K)} {m : ℕ} (hm : ∀ g ∈ G, g.totalDegree ≤ m)
    (k : ℕ) : (Pseq p mg G k).totalDegree ≤ k * ((p - 1) * m) := by
  induction k with
  | zero => simp [Pseq]
  | succ k ih =>
    simp only [Pseq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := (totalDegree_one_sub_pow_le (Qk p mg G (Pseq p mg G k)) (p - 1)).trans
      (Nat.mul_le_mul_left (p - 1) (deg_Qk p mg hm (Pseq p mg G k)))
    rw [Nat.succ_mul]
    omega

theorem deg_Vc (hp : 2 ≤ p) {t : ℕ} {G : Finset (MvPolynomial Var K)} {m : ℕ}
    (hm : ∀ g ∈ G, g.totalDegree ≤ m) (i : G) : (Vc p mg t G i).totalDegree ≤ t * ((p - 1) * m) := by
  unfold Vc
  split_ifs
  · simp
  · refine MvPolynomial.totalDegree_finsetSum_le (fun k hk => ?_)
    have hk := Finset.mem_range.1 hk
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := deg_Pseq p mg hm k
    have h2 := (MvPolynomial.totalDegree_pow (Qk p mg G (Pseq p mg G k)) (p - 2)).trans
      (Nat.mul_le_mul_left (p - 2) (deg_Qk p mg hm (Pseq p mg G k)))
    have h3 : (p - 2) * m ≤ (p - 1) * m := Nat.mul_le_mul_right _ (by omega)
    have h4 : (k + 1) * ((p - 1) * m) ≤ t * ((p - 1) * m) := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at h4
    omega

theorem deg_Phi (hp : 2 ≤ p) {t : ℕ} (ht : 1 ≤ t) {G : Finset (MvPolynomial Var K)} {m : ℕ}
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_35
    (hm : ∀ g ∈ G, g.totalDegree ≤ m) : (Phi p mg t G).totalDegree ≤ t * ((p - 1) * m) := by
  unfold Phi
  split_ifs
  · refine (MvPolynomial.totalDegree_finsetSum_le (fun g hg => hm g hg)).trans ?_
    have : 1 ≤ t * (p - 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    calc m = 1 * m := (one_mul m).symm
      _ ≤ t * (p - 1) * m := Nat.mul_le_mul_right _ this
      _ = t * ((p - 1) * m) := by ring
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (deg_Pseq p mg hm t))
    simp

private theorem wm__gh_jkivilin_536f7510_35 : True := trivial

theorem isBool_Pseq [Fact p.Prime] [CharP K p] {G : Finset (MvPolynomial Var K)}
    (hB : ∀ g ∈ G, IsBool g) (k : ℕ) : IsBool (Pseq p mg G k) := by
  induction k with
  | zero => exact isBool_one
  | succ k ih =>
    exact ih.mul (isBool_one_sub_pow p _ (chooseC_01 p mg G _) (fun i : G => (i : MvPolynomial Var K))
      (fun i => hB i.1 i.2))

theorem isBool_Phi [Fact p.Prime] [CharP K p] (t : ℕ) {G : Finset (MvPolynomial Var K)}
    (hB : ∀ g ∈ G, IsBool g) : IsBool (Phi p mg t G) := by
  unfold Phi
  split_ifs with h
  · rcases Finset.card_le_one_iff_subset_singleton.1 h with ⟨g, hg⟩
    rcases Finset.subset_singleton_iff.1 hg with rfl | rfl
    · simpa using (isBool_zero : IsBool (0 : MvPolynomial Var K))
    · simpa using hB g (Finset.mem_singleton_self g)
  · exact (isBool_Pseq p mg hB t).one_sub

/-- `1/2 ≤ 1 − 1/(2r) ≤ 3/4` when `1 ≤ r ≤ 2`. -/
theorem rfac_bounds (hZ : finrank K mg.Z ≤ 2 * finrank K mg.W) :
    0 ≤ rfac mg ∧ rfac mg ≤ 3 / 4 := by
  have hW : (0 : ℝ) < finrank K mg.W := by exact_mod_cast mg.finrank_W_pos
  have hWZ : (finrank K mg.W : ℝ) ≤ finrank K mg.Z := by exact_mod_cast mg.finrank_W_le
  have hZ' : (finrank K mg.Z : ℝ) ≤ 2 * finrank K mg.W := by exact_mod_cast hZ
  have hZpos : (0 : ℝ) < finrank K mg.Z := lt_of_lt_of_le hW hWZ
  unfold rfac
  set r := (finrank K mg.Z : ℝ) / finrank K mg.W with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hW]; linarith
  have hr2 : r ≤ 2 := by rw [hr, div_le_iff₀ hW]; linarith
  have h1 : 1 / (2 * r) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : 1 / 4 ≤ 1 / (2 * r) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  constructor <;> linarith

/-- **(3.1) iterated `t` times** (the rank part of Section 3.3): `R(P_t) ≤ (1 − 1/(2r))^t dim Z`
for the polynomials of the children of a disjunction. -/
theorem RR_Pseq [Fact p.Prime] [CharP K p] {D : ℕ} (hU : ∀ u ∈ U, SetDepAt T D u) (haD : a ≤ D)
    (hZ : finrank K mg.Z ≤ 2 * finrank K mg.W) {G : Finset (MvPolynomial Var K)}
    (hB : ∀ g ∈ G, IsBool g) {m : ℕ} (hm : ∀ g ∈ G, g.totalDegree ≤ m) (hma : m ≤ a) {t : ℕ}
    (hD : t * ((p - 1) * m) + (p + 1) * a ≤ D) :
    (RR T mg.Z (fun i : G => (i : MvPolynomial Var K)) (Pseq p mg G t) : ℝ) ≤
      rfac mg ^ t * finrank K mg.Z := by
  classical
  have hr := rfac_bounds mg hZ
  have key : ∀ k ≤ t, (RR T mg.Z (fun i : G => (i : MvPolynomial Var K)) (Pseq p mg G k) : ℝ) ≤
      rfac mg ^ k * finrank K mg.Z := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, one_mul]
      exact_mod_cast Submodule.finrank_map_le _ _
    | succ k ih =>
      intro hk
      have hkD : k * ((p - 1) * m) + (p + 1) * a ≤ D :=
        le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) hD
      obtain ⟨c, hc01, hc⟩ := lemma34 p mg hU haD (fun i : G => (i : MvPolynomial Var K))
        (fun i => hB i.1 i.2) (fun i => (hm i.1 i.2).trans hma) (Pseq p mg G k)
        (k * ((p - 1) * m)) (deg_Pseq p mg hm k) hkD
      have hgood := chooseC_good p mg ⟨c, hc01, hc⟩
      calc (RR T mg.Z (fun i : G => (i : MvPolynomial Var K)) (Pseq p mg G (k + 1)) : ℝ)
          ≤ rfac mg * RR T mg.Z (fun i : G => (i : MvPolynomial Var K)) (Pseq p mg G k) :=
            hgood.2
        _ ≤ rfac mg * (rfac mg ^ k * finrank K mg.Z) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hr.1
        _ = rfac mg ^ (k + 1) * finrank K mg.Z := by ring
  exact key t le_rfl

end Phi

/-! ### The parameters (3.2) and the count `2 S (3/4)^t < 1` -/

/-- `t = ⌈4 log(4S + 4)⌉` (natural logarithm). -/
def tPar (S : ℕ) : ℕ := ⌈4 * Real.log (4 * S + 4)⌉₊

/-- `a = ((p − 1) t)^d`. -/
def aPar (p S d : ℕ) : ℕ := ((p - 1) * tPar S) ^ d

theorem tPar_pos (S : ℕ) : 1 ≤ tPar S := by
  unfold tPar
  rw [Nat.one_le_ceil_iff]
  have : (1 : ℝ) < 4 * S + 4 := by have := (Nat.cast_nonneg S : (0 : ℝ) ≤ S); linarith
  have := Real.log_pos this
  linarith

theorem three_quarters_le_exp : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
  have := Real.add_one_le_exp (-1 / 4 : ℝ)
  linarith

/-- `(3/4)^t ≤ 1/(4S+4)`. -/
theorem pow_tPar_le (S : ℕ) : (3 / 4 : ℝ) ^ tPar S ≤ 1 / (4 * S + 4) := by
  have hS : (0 : ℝ) < 4 * S + 4 := by positivity
  have ht : 4 * Real.log (4 * S + 4) ≤ (tPar S : ℝ) := Nat.le_ceil _
  calc (3 / 4 : ℝ) ^ tPar S ≤ Real.exp (-1 / 4) ^ tPar S :=
        pow_le_pow_left₀ (by norm_num) three_quarters_le_exp _
    _ = Real.exp (-(tPar S : ℝ) / 4) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-Real.log (4 * S + 4)) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / (4 * S + 4) := by rw [Real.exp_neg, Real.exp_log hS, one_div]

/-- The count of Section 3.3: `2 S (3/4)^t < 1`. -/
theorem count_lt_one (S : ℕ) : 2 * (S : ℝ) * (3 / 4 : ℝ) ^ tPar S < 1 := by
  have hS : (0 : ℝ) < 4 * S + 4 := by positivity
  have h := pow_tPar_le S
  have h0 : (0 : ℝ) ≤ 2 * S := by positivity
  calc 2 * (S : ℝ) * (3 / 4 : ℝ) ^ tPar S ≤ 2 * S * (1 / (4 * S + 4)) :=
        mul_le_mul_of_nonneg_left h h0
    _ < 1 := by rw [mul_one_div, div_lt_one hS]; linarith

/-! ### One common vector -/

section Common

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Kernels of finitely many maps on `W`: `dim W ≤ dim (W ∩ ⋂ ker f_i) + Σ rank(f_i|W)`. -/
theorem finrank_le_inf_iInf_ker {ι : Type} [DecidableEq ι] {X : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] (f : ∀ i, V →ₗ[K] X i)
    (W : Submodule K V) (s : Finset ι) :
    finrank K W ≤ finrank K (W ⊓ ⨅ i ∈ s, LinearMap.ker (f i) : Submodule K V) +
      ∑ i ∈ s, finrank K (W.map (f i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    apply Submodule.finrank_mono
    intro v hv
    simp only [Submodule.mem_inf, Submodule.mem_iInf]
    exact ⟨hv, fun i hi => by simp at hi⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    set A : Submodule K V := W ⊓ ⨅ i ∈ s, LinearMap.ker (f i) with hA
    have e : (W ⊓ ⨅ i ∈ insert j s, LinearMap.ker (f i) : Submodule K V) =
        A ⊓ LinearMap.ker (f j) := by
      rw [hA]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
      constructor
      · rintro ⟨hw, h⟩
        exact ⟨⟨hw, fun i hi => h i (Or.inr hi)⟩, h j (Or.inl rfl)⟩
      · rintro ⟨⟨hw, h⟩, hjv⟩
        refine ⟨hw, fun i hi => ?_⟩
        rcases hi with rfl | hi
        · exact hjv
        · exact h i hi
    rw [e]
    have h1 := finrank_map_add_inf_ker (f j) A
    have h2 : finrank K (A.map (f j)) ≤ finrank K (W.map (f j)) :=
      Submodule.finrank_mono (Submodule.map_mono inf_le_left)
    omega

/-- A nonzero vector of `W` in the kernels of finitely many maps whose ranks on `W` sum to less
than `dim W`. -/
theorem exists_common_ker {ι : Type} [DecidableEq ι] {X : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] (f : ∀ i, V →ₗ[K] X i)
    (W : Submodule K V) (s : Finset ι) (h : ∑ i ∈ s, finrank K (W.map (f i)) < finrank K W) :
    ∃ ξ ∈ W, ξ ≠ 0 ∧ ∀ i ∈ s, f i ξ = 0 := by
  have h1 := finrank_le_inf_iInf_ker f W s
  have hpos : 0 < finrank K (W ⊓ ⨅ i ∈ s, LinearMap.ker (f i) : Submodule K V) := by omega
  have hne : (W ⊓ ⨅ i ∈ s, LinearMap.ker (f i) : Submodule K V) ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hpos; omega
  obtain ⟨ξ, hξ, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hξ
  exact ⟨ξ, hξ.1, hξ0, hξ.2⟩

end Common

section Xi

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

/-- **The common vector of Section 3.3.** Let `𝒢` be at most `S` sets of children polynomials,
each Boolean of degree at most `m` with `t (p−1) m ≤ a`, and `D ≥ (p+2) a`. With
`t = ⌈4 log(4S+4)⌉` there is a nonzero `ξ ∈ W` with `(1 − B_A) B_{A_i} ξ = 0` for each of them,
i.e. `P_t(G) g ξ = 0` for all `G ∈ 𝒢`, `g ∈ G`. -/
theorem exists_xi (p : ℕ) [Fact p.Prime] [CharP K p] {T : Var → Module.End K V}
    {U : Submodule K V} {a D : ℕ} (mg : MinGrowth T U a) (hU : ∀ u ∈ U, SetDepAt T D u)
    (haD : a ≤ D) (hZ : finrank K mg.Z ≤ 2 * finrank K mg.W) (S : ℕ)
    (𝒢 : Finset (Finset (MvPolynomial Var K))) (hcard : 𝒢.card ≤ S) {m : ℕ}
    (hB : ∀ G ∈ 𝒢, ∀ g ∈ G, IsBool g) (hm : ∀ G ∈ 𝒢, ∀ g ∈ G, g.totalDegree ≤ m)
    (hma : m ≤ a) (hD : tPar S * ((p - 1) * m) + (p + 1) * a ≤ D) :
    ∃ ξ ∈ mg.W, ξ ≠ 0 ∧ ∀ G ∈ 𝒢, ∀ g ∈ G,
      polyOp canonOrd T (Pseq p mg G (tPar S) * g) ξ = 0 := by
  classical
  set t := tPar S
  have hr := rfac_bounds mg hZ
  let f : ∀ G : Finset (MvPolynomial Var K), V →ₗ[K] (G → V) :=
    fun G => FP T (fun i : G => (i : MvPolynomial Var K)) (Pseq p mg G t)
  have hW : ∀ G ∈ 𝒢, (finrank K (mg.W.map (f G)) : ℝ) ≤ (3 / 4 : ℝ) ^ t * finrank K mg.Z := by
    intro G hG
    have h1 : finrank K (mg.W.map (f G)) ≤ RR T mg.Z (fun i : G => (i : MvPolynomial Var K))
        (Pseq p mg G t) := Submodule.finrank_mono (Submodule.map_mono mg.W_le_Z)
    have h2 := RR_Pseq p mg hU haD hZ (hB G hG) (hm G hG) hma hD
    have h3 : rfac mg ^ t ≤ (3 / 4 : ℝ) ^ t := pow_le_pow_left₀ hr.1 hr.2 t
    calc (finrank K (mg.W.map (f G)) : ℝ) ≤ RR T mg.Z (fun i : G => (i : MvPolynomial Var K))
          (Pseq p mg G t) := by exact_mod_cast h1
      _ ≤ rfac mg ^ t * finrank K mg.Z := h2
      _ ≤ (3 / 4 : ℝ) ^ t * finrank K mg.Z :=
          mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
  have hsum : ∑ G ∈ 𝒢, finrank K (mg.W.map (f G)) < finrank K mg.W := by
    have hWpos : (0 : ℝ) < finrank K mg.W := by exact_mod_cast mg.finrank_W_pos
    have hZ' : (finrank K mg.Z : ℝ) ≤ 2 * finrank K mg.W := by exact_mod_cast hZ
    have hc := count_lt_one S
    have hq : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ t := by positivity
    have : (∑ G ∈ 𝒢, finrank K (mg.W.map (f G)) : ℝ) < finrank K mg.W :=
      calc (∑ G ∈ 𝒢, finrank K (mg.W.map (f G)) : ℝ)
          = ∑ G ∈ 𝒢, (finrank K (mg.W.map (f G)) : ℝ) := rfl
        _ ≤ ∑ _G ∈ 𝒢, (3 / 4 : ℝ) ^ t * finrank K mg.Z := Finset.sum_le_sum hW
        _ = 𝒢.card * ((3 / 4 : ℝ) ^ t * finrank K mg.Z) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S * ((3 / 4 : ℝ) ^ t * (2 * finrank K mg.W)) := by
            apply mul_le_mul (by exact_mod_cast hcard) (mul_le_mul_of_nonneg_left hZ' hq)
              (by positivity) (Nat.cast_nonneg _)
        _ = (2 * S * (3 / 4 : ℝ) ^ t) * finrank K mg.W := by ring
        _ < 1 * finrank K mg.W := mul_lt_mul_of_pos_right hc hWpos
        _ = finrank K mg.W := one_mul _
    exact_mod_cast this
  obtain ⟨ξ, hξW, hξ0, hξ⟩ := exists_common_ker f mg.W 𝒢 hsum
  refine ⟨ξ, hξW, hξ0, fun G hG g hg => ?_⟩
  have := congrFun (hξ G hG) ⟨g, hg⟩
  exact this

end Xi

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S5 (part 4). `B_A` for the rule `Φ` of (3.3): Boolean values, degree `((p−1)t)^depth`,
and the disjunctions of the refutation -/

section BPhi

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var] {Fr : Type}

theorem eval_list_sum_bool (l : List (MvPolynomial Var K)) (h : ∀ g ∈ l, IsBool g)
    (x : Var → K) (hx : IsCube x) : ∃ n : ℕ, MvPolynomial.eval x l.sum = n := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_36
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons g l ih =>
    obtain ⟨n, hn⟩ := ih (fun g' hg' => h g' (by simp [hg']))
    rw [List.sum_cons, map_add, hn]
    rcases h g (by simp) x hx with h' | h'
    · exact ⟨n, by rw [h', zero_add]⟩
    · exact ⟨n + 1, by rw [h']; push_cast; ring⟩

private theorem wm__gh_jkivilin_536f7510_36 : True := trivial

theorem deg_list_sum (l : List (MvPolynomial Var K)) {m : ℕ} (h : ∀ g ∈ l, g.totalDegree ≤ m) :
    l.sum.totalDegree ≤ m := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.sum_cons]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h g (by simp)) (ih (fun g' hg' => h g' (by simp [hg']))))

variable (p : ℕ) [Fact p.Prime] [CharP K p] {T : Var → Module.End K V} {U : Submodule K V}
  {a : ℕ} (mg : MinGrowth T U a) (t : ℕ)

/-- "All these polynomials are Boolean-valued on the cube." -/
theorem isBool_B : ∀ X : Fm p (Var ⊕ Fr), IsBool (Bpoly (Phi p mg t) X) := by
  intro X
  induction X using Fm.induct with
  | hvar v =>
    cases v with
    | inl i => rw [B_inl]; exact isBool_X i
    | inr f => rw [B_inr]; exact isBool_zero
  | hneg A ih => rw [B_neg]; exact ih.one_sub
  | hdisj l ih =>
    rw [B_disj]
    apply isBool_Phi
    intro g hg
    obtain ⟨x, hx, rfl⟩ := (mem_Bset _).1 hg
    exact ih x hx
  | hmod j l ih =>
    rw [B_mod]
    intro x hx
    obtain ⟨n, hn⟩ := eval_list_sum_bool (l.map (Bpoly (Phi p mg t))) (by
      intro g hg
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
      exact ih y hy) x hx
    rw [map_sub, map_one, map_pow, map_sub, hn, MvPolynomial.eval_C]
    have := castHom_pow_pred (K := K) p ((n : ZMod p) - j)
    rw [map_sub, map_natCast] at this
    rcases this with h | h <;> rw [h] <;> simp

/-- "Induction on the tree shows that the degree at depth `j` is at most `((p − 1) t)^j`." -/
theorem deg_B (ht : 1 ≤ t) :
    ∀ X : Fm p (Var ⊕ Fr), (Bpoly (Phi p mg t) X).totalDegree ≤ ((p - 1) * t) ^ Fm.depth X := by
  have hp := (Fact.out : p.Prime).two_le
  have hN : 1 ≤ (p - 1) * t := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  intro X
  induction X using Fm.induct with
  | hvar v =>
    cases v with
    | inl i => rw [B_inl, MvPolynomial.totalDegree_X]; simp [Fm.depth]
    | inr f => rw [B_inr]; simp
  | hneg A ih =>
    rw [B_neg, depth_neg]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ih)
    simp
  | hdisj l ih =>
    rw [B_disj]
    have hm : ∀ g ∈ Bset (Phi p mg t) l, g.totalDegree ≤ ((p - 1) * t) ^ (Fm.depth (disj l) - 1) := by
      intro g hg
      obtain ⟨x, hx, rfl⟩ := (mem_Bset _).1 hg
      have := depth_child_disj hx
      exact (ih x hx).trans (Nat.pow_le_pow_right hN (by omega))
    refine (deg_Phi p mg hp ht hm).trans (le_of_eq ?_)
    have h1 : Fm.depth (disj l) = (Fm.depth (disj l) - 1) + 1 := by rw [depth_disj]; omega
    conv_rhs => rw [h1, pow_succ]
    ring
  | hmod j l ih =>
    rw [B_mod]
    set m := ((p - 1) * t) ^ (Fm.depth (mod j l) - 1)
    have hm : ∀ g ∈ l.map (Bpoly (Phi p mg t)), g.totalDegree ≤ m := by
      intro g hg
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
      have := depth_child_mod (j := j) hx
      exact (ih x hx).trans (Nat.pow_le_pow_right hN (by omega))
    have hs : ((l.map (Bpoly (Phi p mg t))).sum -
        MvPolynomial.C (ZMod.castHom (dvd_refl p) K j)).totalDegree ≤ m :=
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (deg_list_sum _ hm) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
    refine (totalDegree_one_sub_pow_le _ _).trans ?_
    have h1 : Fm.depth (mod j l) = (Fm.depth (mod j l) - 1) + 1 := by rw [depth_mod]; omega
    calc (p - 1) * (((l.map (Bpoly (Phi p mg t))).sum -
          MvPolynomial.C (ZMod.castHom (dvd_refl p) K j)).totalDegree) ≤ (p - 1) * m :=
          Nat.mul_le_mul_left _ hs
      _ ≤ (p - 1) * t * m := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = ((p - 1) * t) ^ Fm.depth (mod j l) := by
          conv_rhs => rw [h1, pow_succ]
          ring

end BPhi

section Regs

variable {K : Type} [Field K] {Var : Type} {Fr : Type} {p : ℕ} [CharP K p]

open Classical in
/-- The children-polynomial sets with at least two members, over the disjunction nodes of the
lines `L`: one map of Section 3.3 per such disjunction. -/
def regsL (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K) (L : List (Fm p (Var ⊕ Fr))) :
    Finset (Finset (MvPolynomial Var K)) :=
  ((L.flatMap (fun X => (dkids X).map (Bset Φ))).toFinset).filter (fun G => 2 ≤ G.card)

variable (Φ : Finset (MvPolynomial Var K) → MvPolynomial Var K)

theorem nsub_sub_regsL {L : List (Fm p (Var ⊕ Fr))} {X : Fm p (Var ⊕ Fr)} (hX : X ∈ L) :
    nsub Φ X ⊆ ↑(regsL Φ L) := by
  classical
  rintro G ⟨l, hl, rfl, h2⟩
  simp only [regsL, Finset.coe_filter, Set.mem_setOf_eq, List.mem_toFinset, List.mem_flatMap,
    List.mem_map]
  exact ⟨⟨X, hX, l, hl, rfl⟩, h2⟩

theorem mem_regsL {L : List (Fm p (Var ⊕ Fr))} {G : Finset (MvPolynomial Var K)}
    (hG : G ∈ regsL Φ L) : ∃ X ∈ L, ∃ l ∈ dkids X, Bset Φ l = G := by
  classical
  simp only [regsL, Finset.mem_filter, List.mem_toFinset, List.mem_flatMap, List.mem_map] at hG
  obtain ⟨⟨X, hX, l, hl, rfl⟩, _⟩ := hG
  exact ⟨X, hX, l, hl, rfl⟩

/-- "There are at most `S` such maps." -/
theorem card_regsL (L : List (Fm p (Var ⊕ Fr))) : (regsL Φ L).card ≤ (L.map Fm.size).sum := by
  classical
  unfold regsL
  refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_flatMap]
  simp only [List.length_map]
  exact sum_le_sum_map (fun X _ => length_dkids_le X)

end Regs

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S6 (part 1). Equalities at `ξ` in every context of bounded degree

`Kill T D ξ n f`: `(M f)(T) ξ = 0` for every multiplier `M` with `deg M + n ≤ D`; with `M = 1`
this is `f ≃ 0` of Section 3.3. -/

section KillSec

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {Var : Type}
  [DecidableEq Var]

def Kill (T : Var → Module.End K V) (D : ℕ) (ξ : V) (n : ℕ) (f : MvPolynomial Var K) : Prop :=
  ∀ M : MvPolynomial Var K, M.totalDegree + n ≤ D → polyOp canonOrd T (M * f) ξ = 0

variable {T : Var → Module.End K V} {D : ℕ} {ξ : V}

theorem kill_of_ev (hξ : SetDepAt T D ξ) {n : ℕ} {f : MvPolynomial Var K}
    (hf : f.totalDegree ≤ n) (h : polyOp canonOrd T f ξ = 0) : Kill T D ξ n f := by
  intro M hM
  rw [← polyOp_mul_apply hξ (by omega), h, map_zero]

theorem kill_of_cube (hξ : SetDepAt T D ξ) {n : ℕ} {f : MvPolynomial Var K}
    (hf : f.totalDegree ≤ n) (h : CubeEq f 0) : Kill T D ξ n f := by
  intro M hM
  apply polyOp_eq_zero_of_cube hξ ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
  intro x hx
  rw [map_mul, h x hx, map_zero, mul_zero]

theorem Kill.ev {n : ℕ} {f : MvPolynomial Var K} (h : Kill T D ξ n f) (hn : n ≤ D) :
    polyOp canonOrd T f ξ = 0 := by
  have := h 1 (by rw [MvPolynomial.totalDegree_one]; omega)
  rwa [one_mul] at this

theorem Kill.mono {n n' : ℕ} {f : MvPolynomial Var K} (h : Kill T D ξ n f) (hn : n ≤ n') :
    Kill T D ξ n' f :=
  fun M hM => h M (by omega)

theorem Kill.mul {n k : ℕ} {f : MvPolynomial Var K} (h : Kill T D ξ n f)
    {g : MvPolynomial Var K} (hg : g.totalDegree ≤ k) : Kill T D ξ (n + k) (g * f) := by
  intro M hM
  rw [← mul_assoc]
  exact h (M * g) ((Nat.add_le_add_right (MvPolynomial.totalDegree_mul M g) n).trans (by omega))

theorem Kill.zero (n : ℕ) : Kill T D ξ n (0 : MvPolynomial Var K) := by
  intro M _
  rw [mul_zero, polyOp_zero, LinearMap.zero_apply]

theorem Kill.add {n : ℕ} {f g : MvPolynomial Var K} (hf : Kill T D ξ n f) (hg : Kill T D ξ n g) :
    Kill T D ξ n (f + g) := by
  intro M hM
  rw [mul_add, polyOp_add, LinearMap.add_apply, hf M hM, hg M hM, add_zero]

theorem Kill.neg {n : ℕ} {f : MvPolynomial Var K} (hf : Kill T D ξ n f) :
    Kill T D ξ n (-f) := by
  intro M hM
  rw [mul_neg, polyOp_neg, LinearMap.neg_apply, hf M hM, neg_zero]

theorem Kill.sub {n : ℕ} {f g : MvPolynomial Var K} (hf : Kill T D ξ n f) (hg : Kill T D ξ n g) :
    Kill T D ξ n (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Kill.congr {n : ℕ} {f g : MvPolynomial Var K} (hf : Kill T D ξ n f) (e : f = g) :
    Kill T D ξ n g := e ▸ hf

theorem Kill.sum {ι : Type} (s : Finset ι) {n : ℕ} {f : ι → MvPolynomial Var K}
    (h : ∀ i ∈ s, Kill T D ξ n (f i)) : Kill T D ξ n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Kill.zero n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem deg_one_sub_le (f : MvPolynomial Var K) : (1 - f).totalDegree ≤ f.totalDegree :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) le_rfl)

theorem deg_list_prod_le (l : List (MvPolynomial Var K)) :
    l.prod.totalDegree ≤ (l.map MvPolynomial.totalDegree).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

end KillSec

/-! ### The setting of Lemma 3.5 -/

section Setting

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

/-- The data fixed in Section 3.3 before Lemma 3.5: `W, Z` for `a`, the number of rounds `t`, a
degree bound `m` for the children of the registered disjunctions (`t (p − 1) m ≤ a`), the
registered children sets `𝒢`, and `ξ ∈ W` in the kernels of their maps. -/
structure Setup (p : ℕ) {F : Set (Clause Var)} {D : ℕ} (E : LocalEval K V F D) (a : ℕ) where
  mg : MinGrowth E.T E.U a
  t : ℕ
  m : ℕ
  𝒢 : Finset (Finset (MvPolynomial Var K))
  ξ : V
  hξ : ξ ∈ mg.W
  ht : 1 ≤ t
  hma : t * ((p - 1) * m) ≤ a
  kill : ∀ G ∈ 𝒢, ∀ g ∈ G, polyOp canonOrd E.T (Pseq p mg G t * g) ξ = 0

variable {p : ℕ} {F : Set (Clause Var)} {D : ℕ} {E : LocalEval K V F D} {a : ℕ}
  (st : Setup p E a) {Fr : Type}
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_37

/-- `B_A` for this setting. -/
abbrev Setup.B [CharP K p] (X : Fm p (Var ⊕ Fr)) : MvPolynomial Var K :=
  Bpoly (Phi p st.mg st.t) X

private theorem wm__gh_jkivilin_536f7510_37 : True := trivial

theorem Setup.hξU : st.ξ ∈ E.U := st.mg.le st.hξ

theorem Setup.sd : SetDepAt E.T D st.ξ := le_setDepAt E st.hξU

/-- The formulas the induction meets: all subformula polynomials have degree `≤ a`, and every
non-trivial disjunction is registered with children of degree `≤ m`. Invariant under `Eqv`. -/
def Setup.Adm [CharP K p] (X : Fm p (Var ⊕ Fr)) : Prop :=
  (∀ g ∈ bsub (Phi p st.mg st.t) X, g.totalDegree ≤ a) ∧
    (∀ G ∈ nsub (Phi p st.mg st.t) X, G ∈ st.𝒢 ∧ ∀ g ∈ G, g.totalDegree ≤ st.m)

variable [CharP K p]

theorem Setup.Adm.eqv {X Y : Fm p (Var ⊕ Fr)} (h : st.Adm X) (e : Eqv X Y) : st.Adm Y := by
  obtain ⟨hb, hn⟩ := sub_eqv (fun g => Phi_single p st.mg st.t g) e
  exact ⟨hb ▸ h.1, hn ▸ h.2⟩

theorem Setup.Adm.view {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))} (h : st.Adm X)
    (e : Eqv X (disj l)) {x : Fm p (Var ⊕ Fr)} (hx : x ∈ l) : st.Adm x := by
  obtain ⟨h1, _⟩ := view_sub (fun g => Phi_single p st.mg st.t g) e
  obtain ⟨hb, hn⟩ := h1 x hx
  exact ⟨fun g hg => h.1 g (hb hg), fun G hG => h.2 G (hn hG)⟩

theorem Setup.Adm.neg {A : Fm p (Var ⊕ Fr)} (h : st.Adm (Fm.neg A)) : st.Adm A :=
  ⟨fun g hg => h.1 g (bsub_child_neg A hg), fun G hG => h.2 G (mem_nsub_neg.2 hG)⟩

theorem Setup.Adm.deg {X : Fm p (Var ⊕ Fr)} (h : st.Adm X) : (st.B X).totalDegree ≤ a :=
  h.1 _ (B_mem_bsub X)

theorem Setup.B_eqv {X Y : Fm p (Var ⊕ Fr)} (e : Eqv X Y) : st.B X = st.B Y :=
  Bpoly_eqv (fun g => Phi_single p st.mg st.t g) e

/-- **(A.1), first part.** The complement of a disjunction kills each child:
`(1 − B_C) b_i ≃ 0`, in every context of degree up to `D − a − deg b_i`. -/
theorem Setup.A1a [Fact p.Prime] {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (h : st.Adm X) (e : Eqv X (disj l)) {x : Fm p (Var ⊕ Fr)} (hx : x ∈ l) :
    Kill E.T D st.ξ (a + (st.B x).totalDegree) ((1 - st.B X) * st.B x) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [st.B_eqv e]
  unfold Setup.B
  rw [B_disj]
  have hxB : st.B x ∈ Bset (Phi p st.mg st.t) l := (mem_Bset _).2 ⟨x, hx, rfl⟩
  have hdx : (st.B x).totalDegree ≤ a := (h.view st e hx).deg st
  by_cases hc : (Bset (Phi p st.mg st.t) l).card ≤ 1
  · have hs : Bset (Phi p st.mg st.t) l = {st.B x} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hxB, fun g hg => Finset.card_le_one.1 hc g hg _ hxB⟩
    rw [hs, Phi_single]
    apply kill_of_cube st.sd
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add_right ((deg_one_sub_le _).trans hdx) _)
    · intro y hy
      rcases isBool_B p st.mg st.t x y hy with h0 | h0 <;> simp [h0]
  · have h2 : 2 ≤ (Bset (Phi p st.mg st.t) l).card := by omega
    have hreg := h.2 _ ((view_sub (fun g => Phi_single p st.mg st.t g) e).2 h2)
    rw [one_sub_Phi p st.mg h2]
    apply kill_of_ev st.sd
    · refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
      exact (deg_Pseq p st.mg hreg.2 st.t).trans st.hma
    · exact st.kill _ hreg.1 _ hxB

/-- **(A.1), second part.** A polynomial that kills every child kills the disjunction:
multiply each premise by `V_i` and add. -/
theorem Setup.A1b [Fact p.Prime] {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (h : st.Adm X) (e : Eqv X (disj l)) {n : ℕ} {f : MvPolynomial Var K}
    (hf : ∀ x ∈ l, Kill E.T D st.ξ n (f * st.B x)) : Kill E.T D st.ξ (n + a) (f * st.B X) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [st.B_eqv e]
  unfold Setup.B
  rw [B_disj, Phi_eq_sum p st.mg hp, Finset.mul_sum]
  apply Kill.sum
  intro i _
  obtain ⟨x, hx, hxi⟩ := (mem_Bset _).1 i.2
  have hV : (Vc p st.mg st.t (Bset (Phi p st.mg st.t) l) i).totalDegree ≤ a := by
    by_cases hc : (Bset (Phi p st.mg st.t) l).card ≤ 1
    · simp [Vc, hc]
    · have h2 : 2 ≤ (Bset (Phi p st.mg st.t) l).card := by omega
      have hreg := h.2 _ ((view_sub (fun g => Phi_single p st.mg st.t g) e).2 h2)
      exact (deg_Vc p st.mg hp hreg.2 i).trans st.hma
  have := (hf x hx).mul hV
  refine this.congr ?_
  simp only [Setup.B]
  rw [← hxi]
  ring

/-- Telescoping over the children: `(1 − B_C)(1 − ∏_{x ∈ L} (1 − b_x)) ≃ 0`. -/
theorem Setup.tele [Fact p.Prime] {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (h : st.Adm X) (e : Eqv X (disj l)) :
    ∀ L : List (Fm p (Var ⊕ Fr)), (∀ x ∈ L, x ∈ l) →
      Kill E.T D st.ξ (a + (L.map (fun x => (st.B x).totalDegree)).sum)
        ((1 - st.B X) * (1 - (L.map (fun x => 1 - st.B x)).prod)) := by
  intro L
  induction L with
  | nil => intro _; simp only [List.map_nil, List.prod_nil, sub_self, mul_zero]; exact Kill.zero _
  | cons x L ih =>
    intro hL
    have h1 := ih (fun y hy => hL y (by simp [hy]))
    have h2 := (st.A1a h e (hL x (by simp))).mul
      (deg_list_prod_le ((L.map (fun x => 1 - st.B x))))
    have hdeg : ((L.map (fun x => 1 - st.B x)).map MvPolynomial.totalDegree).sum ≤
        (L.map (fun x => (st.B x).totalDegree)).sum := by
      rw [List.map_map]
      exact sum_le_sum_map (fun y _ => deg_one_sub_le _)
    have h3 := h1.mono (n' := a + (List.map (fun x => (st.B x).totalDegree) (x :: L)).sum)
      (by simp only [List.map_cons, List.sum_cons]; omega)
    have h4 := h2.mono (n' := a + (List.map (fun x => (st.B x).totalDegree) (x :: L)).sum)
      (by simp only [List.map_cons, List.sum_cons]; omega)
    refine (h3.add h4).congr ?_
    simp only [List.map_cons, List.prod_cons]
    ring

/-- The value of a line through the telescoping identity. -/
theorem Setup.tele_ev [Fact p.Prime] {X : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (h : st.Adm X) (e : Eqv X (disj l))
    (hD : a + (l.map (fun x => (st.B x).totalDegree)).sum ≤ D) :
    polyOp canonOrd E.T (1 - st.B X) st.ξ =
      polyOp canonOrd E.T ((1 - st.B X) * (l.map (fun x => 1 - st.B x)).prod) st.ξ := by
  have := (st.tele h e l (fun x hx => hx)).ev hD
  rw [mul_sub, mul_one, polyOp_sub, LinearMap.sub_apply, sub_eq_zero] at this
  exact this

/-- **(A.2) for a binary disjunction:** `1 − B_C ≃ (1 − b_1)(1 − b_2)` in every context of degree
up to `D − 4a`. -/
theorem Setup.A2 [Fact p.Prime] {C x₁ x₂ : Fm p (Var ⊕ Fr)} (h : st.Adm C)
    (e : Eqv C (disj [x₁, x₂])) :
    Kill E.T D st.ξ (4 * a) ((1 - st.B C) - (1 - st.B x₁) * (1 - st.B x₂)) := by
  have d1 := (h.view st e (by simp : x₁ ∈ [x₁, x₂])).deg st
  have d2 := (h.view st e (by simp : x₂ ∈ [x₁, x₂])).deg st
  have ht := (st.tele h e [x₁, x₂] (fun x hx => hx)).mono (n' := 4 * a)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  have hb : Kill E.T D st.ξ (3 * a + a) ((1 - st.B x₁) * (1 - st.B x₂) * st.B C) := by
    apply st.A1b h e
    intro x hx
    apply kill_of_cube st.sd
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
      have := (h.view st e hx).deg st
      have := deg_one_sub_le (st.B x₁)
      have := deg_one_sub_le (st.B x₂)
      omega
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rcases isBool_B p st.mg st.t x y hy with h0 | h0 <;> simp [h0]
      · rcases isBool_B p st.mg st.t x y hy with h0 | h0 <;> simp [h0]
  refine (ht.sub (hb.mono (by omega))).congr ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

end Setting

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S6 (part 2). Exact connectives in context, for the recurrence (2.1) -/

/-- Expressions over four leaves `X, Y, Z, B` with negation and binary disjunction. -/
inductive Ex
  | leaf (i : Fin 4)
  | neg (e : Ex)
  | or2 (e₁ e₂ : Ex)

namespace Ex

def toFm {p : ℕ} {α : Type} (env : Fin 4 → Fm p α) : Ex → Fm p α
  | leaf i => env i
  | neg e => Fm.neg (toFm env e)
  | or2 e₁ e₂ => Fm.disj [toFm env e₁, toFm env e₂]

/-- The exact polynomial of the connectives: `¬` is `1 − ·`, `∨` is `1 − (1 − ·)(1 − ·)`. -/
def exact {R : Type} [CommRing R] (env : Fin 4 → R) : Ex → R
  | leaf i => env i
  | neg e => 1 - exact env e
  | or2 e₁ e₂ => 1 - (1 - exact env e₁) * (1 - exact env e₂)

def leaves : Ex → ℕ
  | leaf _ => 1
  | neg e => leaves e
  | or2 e₁ e₂ => leaves e₁ + leaves e₂

/-- The degree cost, in units of `a`, of replacing all connectives by exact ones. -/
def cost : Ex → ℕ
  | leaf _ => 0
  | neg e => cost e
  | or2 e₁ e₂ => max 4 (max (cost e₁ + 1) (cost e₂ + leaves e₁))

theorem eval_exact {K Var : Type} [Field K] (x : Var → K) (env : Fin 4 → MvPolynomial Var K) :
    ∀ e : Ex, MvPolynomial.eval x (exact env e) = exact (fun i => MvPolynomial.eval x (env i)) e
  | leaf i => rfl
  | neg e => by simp only [exact, map_sub, map_one, eval_exact x env e]
  | or2 e₁ e₂ => by
    simp only [exact, map_sub, map_one, map_mul, eval_exact x env e₁, eval_exact x env e₂]

/-- `Y ↔ ((X ∧ ¬B) ∨ (Z ∧ B))` with leaves `0 = X`, `1 = Y`, `2 = Z`, `3 = B`. -/
def recEx : Ex :=
  let Q := or2 (neg (or2 (neg (leaf 0)) (neg (neg (leaf 3))))) (neg (or2 (neg (leaf 2)) (neg (leaf 3))))
  neg (or2 (neg (or2 (neg (leaf 1)) Q)) (neg (or2 (leaf 1) (neg Q))))

theorem toFm_recEx {p : ℕ} {α : Type} (j : ZMod p) (l : List (Fm p α)) (B : Fm p α) :
    recEx.toFm ![Fm.mod j l, Fm.mod j (l ++ [B]), Fm.mod (j - 1) l, B] = recAx j l B := rfl

theorem cost_recEx : recEx.cost = 12 := by decide

theorem leaves_recEx : recEx.leaves = 10 := by decide

/-- On Boolean values with `Y = X` when `B = 0` and `Y = Z` when `B = 1`, the recurrence
evaluates exactly to one. -/
theorem exact_recEx {K : Type} [Field K] (v : Fin 4 → K) (h0 : v 0 = 0 ∨ v 0 = 1)
    (h2 : v 2 = 0 ∨ v 2 = 1) (h3 : v 3 = 0 ∨ v 3 = 1) (hu0 : v 3 = 0 → v 1 = v 0)
    (hu1 : v 3 = 1 → v 1 = v 2) : recEx.exact v = 1 := by
  rcases h3 with a3 | a3
  · have a1 := hu0 a3
    rcases h0 with a0 | a0 <;> simp [recEx, exact, a0, a1, a3]
  · have a1 := hu1 a3
    rcases h2 with a2 | a2 <;> simp [recEx, exact, a1, a2, a3]

end Ex

section Rules

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]
variable {p : ℕ} {F : Set (Clause Var)} {D : ℕ} {E : LocalEval K V F D} {a : ℕ}
  (st : Setup p E a) {Fr : Type} [CharP K p]

theorem Setup.B_neg' (A : Fm p (Var ⊕ Fr)) : st.B (Fm.neg A) = 1 - st.B A := B_neg _ A

theorem mul_le_mul_a {x y : ℕ} (a : ℕ) (h : x ≤ y) : x * a ≤ y * a := Nat.mul_le_mul_right a h

/-- **The connectives of an expression may be replaced by exact ones at `ξ`**, in context:
`B_e ≃ exact(e)` for multipliers of degree up to `D − cost(e) a` (the paper's replacement of
outer connectives using (A.2)). -/
theorem Setup.exact_kill [Fact p.Prime] (envF : Fin 4 → Fm p (Var ⊕ Fr)) :
    ∀ e : Ex, st.Adm (e.toFm envF) →
      Kill E.T D st.ξ (e.cost * a) (st.B (e.toFm envF) - e.exact (fun i => st.B (envF i))) ∧
        (e.exact (fun i => st.B (envF i))).totalDegree ≤ e.leaves * a
  | Ex.leaf i, h => by
    refine ⟨?_, ?_⟩
    · simp only [Ex.toFm, Ex.exact, sub_self]; exact Kill.zero _
    · simp only [Ex.exact, Ex.leaves, one_mul]; exact h.deg st
  | Ex.neg e, h => by
    have ih := exact_kill envF e (Setup.Adm.neg st h)
    refine ⟨?_, ?_⟩
    · simp only [Ex.toFm, Ex.exact, Ex.cost]
      rw [st.B_neg']
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_38
      exact ih.1.neg.congr (by ring)
    · simp only [Ex.exact, Ex.leaves]
      exact (deg_one_sub_le _).trans ih.2
  | Ex.or2 e₁ e₂, h => by
    have e0 : Eqv (Ex.toFm envF (Ex.or2 e₁ e₂)) (disj [e₁.toFm envF, e₂.toFm envF]) := Eqv.refl _
    have h1 := Setup.Adm.view st h e0 (by simp : e₁.toFm envF ∈ [e₁.toFm envF, e₂.toFm envF])
    have h2 := Setup.Adm.view st h e0 (by simp : e₂.toFm envF ∈ [e₁.toFm envF, e₂.toFm envF])
    have ih1 := exact_kill envF e₁ h1
    have ih2 := exact_kill envF e₂ h2
    have hA2 := st.A2 h e0
    have d2 := h2.deg st
    refine ⟨?_, ?_⟩
    · have k1 := ih1.1.mul (deg_one_sub_le (st.B (e₂.toFm envF)) |>.trans d2)
      have k2 := ih2.1.mul ((deg_one_sub_le (e₁.exact (fun i => st.B (envF i)))).trans ih1.2)
      have c1 : e₁.cost * a + a ≤ (Ex.or2 e₁ e₂).cost * a := by
        rw [← Nat.succ_mul]; exact mul_le_mul_a a (by simp only [Ex.cost]; omega)
      have c2 : e₂.cost * a + e₁.leaves * a ≤ (Ex.or2 e₁ e₂).cost * a := by
        rw [← Nat.add_mul]; exact mul_le_mul_a a (by simp only [Ex.cost]; omega)
      have c3 : 4 * a ≤ (Ex.or2 e₁ e₂).cost * a :=
        mul_le_mul_a a (by simp only [Ex.cost]; omega)
      refine ((hA2.mono c3).neg.add ((k1.mono c1).add (k2.mono c2))).congr ?_
      simp only [Ex.toFm, Ex.exact]
      ring
    · simp only [Ex.exact, Ex.leaves]
      refine (deg_one_sub_le _).trans ((MvPolynomial.totalDegree_mul _ _).trans ?_)
      have := (deg_one_sub_le (e₁.exact (fun i => st.B (envF i)))).trans ih1.2
      have := (deg_one_sub_le (e₂.exact (fun i => st.B (envF i)))).trans ih2.2
      rw [Nat.add_mul]; omega

/-- On the cube, `Y` agrees with `X` when `B = 0` and with `Z` when `B = 1`. -/
theorem Setup.mod_facts (j : ZMod p) (l : List (Fm p (Var ⊕ Fr))) (Bf : Fm p (Var ⊕ Fr))
    (x : Var → K) :
    (MvPolynomial.eval x (st.B Bf) = 0 →
      MvPolynomial.eval x (st.B (Fm.mod j (l ++ [Bf]))) = MvPolynomial.eval x (st.B (Fm.mod j l))) ∧
    (MvPolynomial.eval x (st.B Bf) = 1 →
      MvPolynomial.eval x (st.B (Fm.mod j (l ++ [Bf]))) =
        MvPolynomial.eval x (st.B (Fm.mod (j - 1) l))) := by
  simp only [Setup.B, B_mod, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero, map_sub, map_one, map_pow, map_add, MvPolynomial.eval_C,
    map_sub (ZMod.castHom (dvd_refl p) K) j 1, map_one]
  constructor
  · intro h; rw [h, add_zero]
  · intro h; rw [h]; ring_nf

/-- A line whose children product `∏ (1 − b_i)` vanishes on the cube has value one. -/
theorem Setup.cube_line [Fact p.Prime] {Y : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (hY : st.Adm Y) (e : Eqv Y (disj l))
    (hD : a + (l.map (fun x => (st.B x).totalDegree)).sum ≤ D)
    (hc : CubeEq (l.map (fun x => 1 - st.B x)).prod 0) :
    polyOp canonOrd E.T (1 - st.B Y) st.ξ = 0 := by
  rw [st.tele_ev hY e hD]
  apply polyOp_eq_zero_of_cube st.sd
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := (deg_one_sub_le (st.B Y)).trans (hY.deg st)
    have h2 := deg_list_prod_le (l.map (fun x => 1 - st.B x))
    have h3 : ((l.map (fun x => 1 - st.B x)).map MvPolynomial.totalDegree).sum ≤
        (l.map (fun x => (st.B x).totalDegree)).sum := by
      rw [List.map_map]; exact sum_le_sum_map (fun y _ => deg_one_sub_le _)
    omega
  · intro y hy
    rw [map_mul, hc y hy, map_zero, mul_zero]

private theorem wm__gh_jkivilin_536f7510_38 : True := trivial

theorem sum_map_le_length_mul {β : Type} (l : List β) (f : β → ℕ) {c : ℕ} (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h b (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    rw [Nat.succ_mul]; omega

theorem Setup.deg_sum_view {Y : Fm p (Var ⊕ Fr)} {l : List (Fm p (Var ⊕ Fr))}
    (hY : st.Adm Y) (e : Eqv Y (disj l)) :
    (l.map (fun x => (st.B x).totalDegree)).sum ≤ l.length * a :=
  sum_map_le_length_mul l _ (fun x hx => (hY.view st e hx).deg st)

end Rules

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S6 (part 3). Lemma 3.5: every line has value one at `ξ` -/

/-- The four leaves of the recurrence (2.1). -/
def recEnv {p : ℕ} {α : Type} (j : ZMod p) (l : List (Fm p α)) (B : Fm p α) : Fin 4 → Fm p α :=
  ![Fm.mod j l, Fm.mod j (l ++ [B]), Fm.mod (j - 1) l, B]

section Lemma35

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]
variable {p : ℕ} {F : Set (Clause Var)} {D : ℕ} {E : LocalEval K V F D} {a : ℕ}
  (st : Setup p E a) {Fr : Type} [CharP K p] [Fact p.Prime]

/-- **One inference (Appendix A).** If every premise has value one at `ξ`, so does the
conclusion. Degree budget: `12 a` (the recurrence; every other rule needs at most `4 a`) and
`a + |C|` for an initial clause `C`. -/
theorem Setup.step_ok (hD : 12 * a ≤ D) (hw : ∀ C ∈ F, a + C.card ≤ D)
    {L : List (Fm p (Var ⊕ Fr))} {Y : Fm p (Var ⊕ Fr)} (hs : Step F L Y) (hY : st.Adm Y)
    (hL : ∀ X ∈ L, st.Adm X ∧ polyOp canonOrd E.T (1 - st.B X) st.ξ = 0) :
    polyOp canonOrd E.T (1 - st.B Y) st.ξ = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have prev : ∀ X ∈ L, Kill E.T D st.ξ a (1 - st.B X) := fun X hX =>
    kill_of_ev st.sd ((deg_one_sub_le _).trans ((hL X hX).1.deg st)) (hL X hX).2
  have dY := hY.deg st
  have dR : (1 - st.B Y).totalDegree ≤ a := (deg_one_sub_le _).trans dY
  cases hs with
  | init C hC h =>
    have hdl : ∀ x ∈ C.toList.map (litFm (p := p) (Fr := Fr)), (st.B x).totalDegree ≤ 1 := by
      intro x hx
      obtain ⟨⟨i, b⟩, _, rfl⟩ := List.mem_map.1 hx
      cases b
      · simp only [litFm]
        rw [st.B_neg']
        refine (deg_one_sub_le _).trans ?_
        simp [Setup.B, B_inl]
      · simp [litFm, Setup.B, B_inl]
    have hsum := sum_map_le_length_mul _ _ hdl
    rw [List.length_map, Finset.length_toList, mul_one] at hsum
    have hprod : ((C.toList.map (litFm (p := p) (Fr := Fr))).map (fun x => 1 - st.B x)).prod =
        fC K C := by
      rw [List.map_map, Finset.prod_map_toList]
      unfold fC
      apply Finset.prod_congr rfl
      rintro ⟨i, b⟩ _
      cases b <;> simp [litFm, Setup.B, B_inl, B_neg]
    have hdf : (fC K C).totalDegree ≤ C.card := by
      rw [← hprod]
      refine (deg_list_prod_le _).trans ?_
      rw [List.map_map]
      exact (sum_le_sum_map (g := fun x => (st.B x).totalDegree)
        (fun y _ => deg_one_sub_le _)).trans hsum
    have hwC := hw C hC
    rw [st.tele_ev hY h (by omega), hprod, ← polyOp_mul_apply st.sd (by omega),
      E.kill C hC _ st.hξU, map_zero]
  | em A h =>
    apply st.cube_line hY h
    · have := st.deg_sum_view hY h
      simp only [List.length_cons, List.length_nil] at this
      omega
    · intro y hy
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, st.B_neg']
      rcases isBool_B p st.mg st.t A y hy with h0 | h0 <;> simp [h0]
  | weak1 X B hX h =>
    have hXl : X ∈ [X, B] := by simp
    have k1 := (prev X hX).mul dR
    have k2 := (st.A1a hY h hXl).mono (n' := a + a) (by have := (hL X hX).1.deg st; omega)
    exact ((k1.add k2).congr (by ring)).ev (by omega)
  | weak2 X Γ Δ hX hX' h =>
    have hXA := (hL X hX).1
    have kx : ∀ x ∈ Γ, Kill E.T D st.ξ (2 * a) ((1 - st.B Y) * st.B x) := fun x hx =>
      (st.A1a hY h (List.mem_append_left Δ hx)).mono
        (by have := (hY.view st h (List.mem_append_left Δ hx)).deg st; omega)
    have k1 := st.A1b hXA hX' kx
    have k2 := ((prev X hX).mul dR).mono (n' := 2 * a + a) (by omega)
    exact ((k1.add k2).congr (by ring)).ev (by omega)
  | cut X₁ X₂ A Γ Δ h₁ h₂ e₁ e₂ h =>
    have hA1 := (hL X₁ h₁).1
    have hA2 := (hL X₂ h₂).1
    have hAA : st.Adm A := hA1.view st e₁ (by simp)
    have dA := hAA.deg st
    have dA' := (deg_one_sub_le (st.B A)).trans dA
    have f1 : Kill E.T D st.ξ (3 * a + a) ((1 - st.B Y) * (1 - st.B A)) := by
      have kc : ∀ x ∈ Γ ++ [A], Kill E.T D st.ξ (3 * a)
          ((1 - st.B Y) * (1 - st.B A) * st.B x) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := (st.A1a hY h (List.mem_append_left Δ hx)).mono (n' := 2 * a)
            (by have := (hY.view st h (List.mem_append_left Δ hx)).deg st; omega)
          exact ((this.mul dA').congr (by ring)).mono (by omega)
        · rw [List.mem_singleton] at hx
          subst hx
          apply kill_of_cube st.sd
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
            omega
          · intro y hy
            rcases isBool_B p st.mg st.t x y hy with h0 | h0 <;> simp [h0]
      have k1 := st.A1b hA1 e₁ kc
      have k2 := ((prev X₁ h₁).mul (n := a)
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add dR dA'))).mono
        (n' := 3 * a + a) (by omega)
      exact (k1.add k2).congr (by ring)
    have f2 : Kill E.T D st.ξ (3 * a + a) ((1 - st.B Y) * st.B A) := by
      have kc : ∀ x ∈ Δ ++ [Fm.neg A], Kill E.T D st.ξ (3 * a)
          ((1 - st.B Y) * st.B A * st.B x) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := (st.A1a hY h (List.mem_append_right Γ hx)).mono (n' := 2 * a)
            (by have := (hY.view st h (List.mem_append_right Γ hx)).deg st; omega)
          exact ((this.mul dA).congr (by ring)).mono (by omega)
        · rw [List.mem_singleton] at hx
          subst hx
          rw [st.B_neg']
          apply kill_of_cube st.sd
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
            omega
          · intro y hy
            rcases isBool_B p st.mg st.t A y hy with h0 | h0 <;> simp [h0]
      have k1 := st.A1b hA2 e₂ kc
      have k2 := ((prev X₂ h₂).mul (n := a)
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add dR dA))).mono
        (n' := 3 * a + a) (by omega)
      exact (k1.add k2).congr (by ring)
    exact ((f1.add f2).congr (by ring)).ev (by omega)
  | merge X Γ Δ hX e h =>
    have hXA := (hL X hX).1
    have hG : st.Adm (Fm.disj Γ) := hXA.view st e (by simp)
    have kΓ : ∀ x ∈ Γ, Kill E.T D st.ξ (2 * a) ((1 - st.B Y) * st.B x) := fun x hx =>
      (st.A1a hY h (List.mem_append_left Δ hx)).mono
        (by have := (hY.view st h (List.mem_append_left Δ hx)).deg st; omega)
    have kG := st.A1b hG (Eqv.refl _) kΓ
    have kc : ∀ x ∈ Fm.disj Γ :: Δ, Kill E.T D st.ξ (2 * a + a) ((1 - st.B Y) * st.B x) := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact kG
      · exact (st.A1a hY h (List.mem_append_right Γ hx)).mono
          (by have := (hY.view st h (List.mem_append_right Γ hx)).deg st; omega)
    have k1 := st.A1b hXA e kc
    have k2 := ((prev X hX).mul dR).mono (n' := 2 * a + a + a) (by omega)
    exact ((k1.add k2).congr (by ring)).ev (by omega)
  | unmerge X Γ Δ hX e h =>
    have hXA := (hL X hX).1
    have hG : st.Adm (Fm.disj Γ) := hY.view st h (by simp)
    have dG := hG.deg st
    have kG := (st.A1a hY h (by simp : Fm.disj Γ ∈ Fm.disj Γ :: Δ)).mono (n' := 2 * a)
      (by omega)
    have kc : ∀ x ∈ Γ ++ Δ, Kill E.T D st.ξ (2 * a + a) ((1 - st.B Y) * st.B x) := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have dx := (hG.view st (Eqv.refl _) hx).deg st
        have k1 := kG.mul dx
        have k2 := ((st.A1a hG (Eqv.refl _) hx).mono (n' := 2 * a) (by omega)).mul dR
        exact (k1.add k2).congr (by ring)
      · exact (st.A1a hY h (List.mem_cons_of_mem _ hx)).mono
          (by have := (hY.view st h (List.mem_cons_of_mem _ hx)).deg st; omega)
    have k1 := st.A1b hXA e kc
    have k2 := ((prev X hX).mul dR).mono (n' := 2 * a + a + a) (by omega)
    exact ((k1.add k2).congr (by ring)).ev (by omega)
  | mod0 h =>
    have hB : st.B (Fm.mod (0 : ZMod p) ([] : List (Fm p (Var ⊕ Fr)))) = 1 := by
      simp [Setup.B, B_mod, zero_pow (by omega : p - 1 ≠ 0)]
    rw [st.B_eqv h, hB, sub_self, polyOp_zero, LinearMap.zero_apply]
  | modj j hj h =>
    have hj' : (-j) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 hj)
    have hpow : (0 - MvPolynomial.C (ZMod.castHom (dvd_refl p) K j) :
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_39
        MvPolynomial Var K) ^ (p - 1) = 1 := by
      rw [zero_sub, ← MvPolynomial.C_neg, ← map_neg (ZMod.castHom (dvd_refl p) K),
        ← MvPolynomial.C_pow, ← map_pow, hj', map_one, MvPolynomial.C_1]
    have hB : st.B (Fm.neg (Fm.mod j ([] : List (Fm p (Var ⊕ Fr))))) = 1 := by
      rw [st.B_neg']
      simp only [Setup.B, B_mod, List.map_nil, List.sum_nil]
      rw [hpow]
      ring
    rw [st.B_eqv h, hB, sub_self, polyOp_zero, LinearMap.zero_apply]
  | recur j l B h =>
    have hR : Ex.recEx.toFm (recEnv j l B) = recAx j l B := Ex.toFm_recEx j l B
    have hA : st.Adm (Ex.recEx.toFm (recEnv j l B)) := by rw [hR]; exact hY.eqv st h
    have k := st.exact_kill (recEnv j l B) Ex.recEx hA
    rw [Ex.cost_recEx, Ex.leaves_recEx] at k
    have kc : Kill E.T D st.ξ (12 * a)
        (1 - Ex.recEx.exact (fun i => st.B (recEnv j l B i))) := by
      refine (kill_of_cube st.sd (n := 10 * a) ((deg_one_sub_le _).trans k.2) ?_).mono
        (by omega)
      intro y hy
      have mf := st.mod_facts j l B y
      rw [map_sub, map_one, Ex.eval_exact, Ex.exact_recEx, sub_self, map_zero]
      · exact isBool_B p st.mg st.t (Fm.mod j l) y hy
      · exact isBool_B p st.mg st.t (Fm.mod (j - 1) l) y hy
      · exact isBool_B p st.mg st.t B y hy
      · exact mf.1
      · exact mf.2
    rw [st.B_eqv h, ← hR]
    exact ((kc.sub k.1).congr (by ring)).ev hD
  | cl1 j l B h =>
    apply st.cube_line hY h
    · have := st.deg_sum_view hY h
      simp only [List.length_cons, List.length_nil] at this
      omega
    · intro y hy
      have mf := st.mod_facts j l B y
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, st.B_neg',
        map_mul, map_sub, map_one, map_zero]
      rcases isBool_B p st.mg st.t B y hy with u | u
      · rw [mf.1 u]
        rcases isBool_B p st.mg st.t (Fm.mod j l) y hy with x0 | x0 <;> simp [u, x0]
      · simp [u]
  | cl2 j l B h =>
    apply st.cube_line hY h
    · have := st.deg_sum_view hY h
      simp only [List.length_cons, List.length_nil] at this
      omega
    · intro y hy
      have mf := st.mod_facts j l B y
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, st.B_neg',
        map_mul, map_sub, map_one, map_zero]
      rcases isBool_B p st.mg st.t B y hy with u | u
      · rw [mf.1 u]
        rcases isBool_B p st.mg st.t (Fm.mod j l) y hy with x0 | x0 <;> simp [u, x0]
      · simp [u]
  | cl3 j l B h =>
    apply st.cube_line hY h
    · have := st.deg_sum_view hY h
      simp only [List.length_cons, List.length_nil] at this
      omega
    · intro y hy
      have mf := st.mod_facts j l B y
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, st.B_neg',
        map_mul, map_sub, map_one, map_zero]
      rcases isBool_B p st.mg st.t B y hy with u | u
      · simp [u]
      · rw [mf.2 u]
        rcases isBool_B p st.mg st.t (Fm.mod (j - 1) l) y hy with x0 | x0 <;> simp [u, x0]
  | cl4 j l B h =>
    apply st.cube_line hY h
    · have := st.deg_sum_view hY h
      simp only [List.length_cons, List.length_nil] at this
      omega
    · intro y hy
      have mf := st.mod_facts j l B y
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, st.B_neg',
        map_mul, map_sub, map_one, map_zero]
      rcases isBool_B p st.mg st.t B y hy with u | u
      · simp [u]
      · rw [mf.2 u]
        rcases isBool_B p st.mg st.t (Fm.mod (j - 1) l) y hy with x0 | x0 <;> simp [u, x0]

/-- **Lemma 3.5 (preservation of lines).** Every line `A` of a valid list satisfies
`B_A ≃ 1`, i.e. `(1 − B_A)(T) ξ = 0`. -/
theorem Setup.lemma35 (hD : 12 * a ≤ D) (hw : ∀ C ∈ F, a + C.card ≤ D)
    {L : List (Fm p (Var ⊕ Fr))} (hv : Valid F L) (hA : ∀ X ∈ L, st.Adm X) :
    ∀ X ∈ L, polyOp canonOrd E.T (1 - st.B X) st.ξ = 0 := by
  induction hv with
  | nil => intro X hX; simp at hX
  | @snoc L' Y hv' hs ih =>
    have ih' := ih (fun X hX => hA X (List.mem_append_left _ hX))
    intro X hX
    rcases List.mem_append.1 hX with hX | hX
    · exact ih' X hX
    · rw [List.mem_singleton] at hX
      subst hX
      exact st.step_ok hD hw hs (hA _ (by simp))
        (fun Z hZ => ⟨hA Z (List.mem_append_left _ hZ), ih' Z hZ⟩)

end Lemma35

end SP363
namespace SP363

open SP362 Fm Module

/-! ## S7. Proposition 3.2 -/

section Prop32

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Var : Type} [DecidableEq Var]

private theorem wm__gh_jkivilin_536f7510_39 : True := trivial

theorem depth_le_of_mem {p : ℕ} {Fr : Type} {F : Set (Clause Var)} (R : Refutation p F Fr)
    {X : Fm p (Var ⊕ Fr)} (hX : X ∈ R.lines) : X.depth ≤ R.depth :=
  le_foldr_max (List.mem_map_of_mem hX)

/-- **Proposition 3.2 with its degree budget made explicit.** Let `a = ((p−1)t)^d`,
`t = ⌈4 log(4S+4)⌉`. A refutation of depth at most `d ≥ 1` and size `S` contradicts a local
evaluation through degree `D` with `dim V ≤ 2 dim U` as soon as `(p + 2) a ≤ D`, `12 a ≤ D` and
`a + |C| ≤ D` for every clause `C`. -/
theorem prop32_core (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)} {D : ℕ}
    (E : LocalEval K V F D) (hV : 0 < finrank K V) (hU : finrank K V ≤ 2 * finrank K E.U)
    {Fr : Type} (R : Refutation p F Fr) (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d)
    (hD1 : (p + 2) * aPar p R.size d ≤ D) (hD2 : 12 * aPar p R.size d ≤ D)
    (hw : ∀ C ∈ F, aPar p R.size d + C.card ≤ D) : False := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have ht1 : 1 ≤ tPar R.size := tPar_pos R.size
  have hN1 : 1 ≤ (p - 1) * tPar R.size :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hma : tPar R.size * ((p - 1) * ((p - 1) * tPar R.size) ^ (d - 1)) = aPar p R.size d := by
    unfold aPar
    have : d = (d - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hmle : ((p - 1) * tPar R.size) ^ (d - 1) ≤ aPar p R.size d :=
    Nat.pow_le_pow_right hN1 (by omega)
  have hU0 : E.U ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hU
    omega
  obtain ⟨mg⟩ := exists_minGrowth E.T (aPar p R.size d) hU0
  have hZ := mg.finrank_Z_le hU
  have hUD : ∀ u ∈ E.U, SetDepAt E.T D u := fun u hu => le_setDepAt E hu
  have haD : aPar p R.size d ≤ D := by omega
  have hkid : ∀ X ∈ R.lines, ∀ l ∈ dkids X, ∀ g ∈ Bset (Phi p mg (tPar R.size)) l,
      IsBool g ∧ g.totalDegree ≤ ((p - 1) * tPar R.size) ^ (d - 1) := by
    intro X hX l hl g hg
    obtain ⟨x, hx, rfl⟩ := (mem_Bset _).1 hg
    refine ⟨isBool_B p mg (tPar R.size) x, ?_⟩
    have h1 := depth_dkids X l hl x hx
    have h2 := depth_le_of_mem R hX
    exact (deg_B p mg (tPar R.size) ht1 x).trans (Nat.pow_le_pow_right hN1 (by omega))
  have hG : ∀ G ∈ regsL (Phi p mg (tPar R.size)) R.lines, ∀ g ∈ G,
      IsBool g ∧ g.totalDegree ≤ ((p - 1) * tPar R.size) ^ (d - 1) := by
    intro G hG g hg
    obtain ⟨X, hX, l, hl, rfl⟩ := mem_regsL _ hG
    exact hkid X hX l hl g hg
  obtain ⟨ξ, hξW, hξ0, hkill⟩ := exists_xi p mg hUD haD hZ R.size
    (regsL (Phi p mg (tPar R.size)) R.lines) (card_regsL _ R.lines)
    (fun G' hG' g hg => (hG G' hG' g hg).1) (fun G' hG' g hg => (hG G' hG' g hg).2) hmle
    (by rw [hma]; linarith)
  let st : Setup p E (aPar p R.size d) :=
    { mg := mg, t := tPar R.size, m := ((p - 1) * tPar R.size) ^ (d - 1),
      𝒢 := regsL (Phi p mg (tPar R.size)) R.lines, ξ := ξ, hξ := hξW, ht := ht1,
      hma := hma.le, kill := hkill }
  have hAdm : ∀ X ∈ R.lines, st.Adm X := by
    intro X hX
    refine ⟨?_, ?_⟩
    · rintro g ⟨Y, hY, rfl⟩
      have h1 := depth_subs X Y hY
      have h2 := depth_le_of_mem R hX
      exact (deg_B p mg (tPar R.size) ht1 Y).trans (Nat.pow_le_pow_right hN1 (by omega))
    · intro G hGX
      refine ⟨nsub_sub_regsL _ hX hGX, ?_⟩
      obtain ⟨l, hl, rfl, _⟩ := hGX
      exact fun g hg => (hkid X hX l hl g hg).2
  have h35 := st.lemma35 hD2 hw R.valid hAdm
  obtain ⟨Y, hYl, hYb⟩ := R.last
  have hval := h35 Y (List.mem_of_getLast? hYl)
  have hB : st.B Y = 0 := by
    rw [st.B_eqv hYb]
    simp [Setup.B, bot, B_disj, Bset, Phi]
  rw [hB, sub_zero, polyOp_one, Module.End.one_apply] at hval
  exact hξ0 hval

/-- **Proposition 3.2 (size versus degree).** Suppose a CNF of width at most three has a local
evaluation through degree `D` over a field of characteristic `p` with `dim U ≥ dim V / 2`
(`V ≠ 0` finite-dimensional). If it has a refutation of depth at most `d ≥ 1` and size `S` in
the system of Section 2.2 (as formalised in `Refutation`), then
`D < 100 (p + 1) ((p − 1) ⌈4 log(4S + 4)⌉)^d`. -/
theorem prop32 (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)}
    (hF : ∀ C ∈ F, C.card ≤ 3) {D : ℕ} (E : LocalEval K V F D) (hV : 0 < finrank K V)
    (hU : finrank K V ≤ 2 * finrank K E.U) {Fr : Type} (R : Refutation p F Fr) (d : ℕ)
    (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have hp := (Fact.out : p.Prime).two_le
  have ha1 : 1 ≤ aPar p R.size d :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (tPar_pos R.size))
  by_contra hcon
  rw [not_lt] at hcon
  have hcon' : 100 * (p + 1) * aPar p R.size d ≤ D := hcon
  apply prop32_core p E hV hU R d hd hdepth
  · nlinarith
  · nlinarith
  · intro C hC
    have := hF C hC
    nlinarith

/-- **Constant width (cf. 350's Proposition 3.2').** For clauses of width at most `w` the same
holds with `D < max(100 (p + 1) a, a + w)`, `a = ((p − 1) ⌈4 log(4S + 4)⌉)^d`: the width enters
only through the initial clauses, where the telescoping identity costs `a + |C|`. -/
theorem prop32_width (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)} (w : ℕ)
    (hF : ∀ C ∈ F, C.card ≤ w) {D : ℕ} (E : LocalEval K V F D) (hV : 0 < finrank K V)
    (hU : finrank K V ≤ 2 * finrank K E.U) {Fr : Type} (R : Refutation p F Fr) (d : ℕ)
    (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < max (100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d)
      (((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d + w) := by
  have hp := (Fact.out : p.Prime).two_le
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : 100 * (p + 1) * aPar p R.size d ≤ D := (le_max_left _ _).trans hcon
  have h2 : aPar p R.size d + w ≤ D := (le_max_right _ _).trans hcon
  apply prop32_core p E hV hU R d hd hdepth
  · nlinarith
  · nlinarith
  · intro C hC
    have := hF C hC
    omega

end Prop32

end SP363

/-! ## Axiom checks -/

-- S1
#print axioms SP363.no_refutation_of_sat
#print axioms SP363.refX
#print axioms SP363.refX_size
#print axioms SP363.refX_depth
#print axioms SP363.refMod
#print axioms SP363.refMod_size
#print axioms SP363.refMod_depth
#print axioms SP363.recAx_first_conjunct
-- S2
#print axioms SP363.polyOp_cube_eq
#print axioms SP363.polyOp_mul_apply
#print axioms SP363.boolEval_U
#print axioms SP363.boolEval_U_mul
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_40
-- S3
#print axioms SP363.exists_minGrowth
#print axioms SP363.MinGrowth.finrank_Z_le
#print axioms SP363.MinGrowth.setDep_Z
#print axioms SP363.lemma33
#print axioms SP363.lemma33_real
-- S4
#print axioms SP363.half_rank_claim
#print axioms SP363.lemma34
-- S5
#print axioms SP363.Bpoly_eqv
#print axioms SP363.sub_eqv
#print axioms SP363.Phi_eq_sum
#print axioms SP363.RR_Pseq
#print axioms SP363.count_lt_one
#print axioms SP363.exists_xi
#print axioms SP363.isBool_B
#print axioms SP363.deg_B
#print axioms SP363.card_regsL
-- S6
#print axioms SP363.Setup.A1a
#print axioms SP363.Setup.A1b
#print axioms SP363.Setup.A2
#print axioms SP363.Setup.exact_kill
#print axioms SP363.Setup.step_ok
#print axioms SP363.Setup.lemma35
-- S7
#print axioms SP363.prop32_core
#print axioms SP363.prop32
#print axioms SP363.prop32_width

/-! ## S8. The chain for `q ≥ 3`: spectral hypotheses ⇒ size bound

Conditional on 361's spectral hypotheses `HypBe` on at least `(1 − δS) q^m` labelings (not proved
here or in 360–362). With `D = L`, `K = \overline{F_p}`. The total charge `Σ β` is not needed for
the proof; if `Σ β = 0` the formula is satisfiable on a connected graph and has no refutation, so
the statement is interesting only for a non-zero total charge. -/

namespace SP363C

open SP362 SP363 Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The clauses of the Tseitin CNF have width at most `max q Δ` when all degrees are at most
`Δ` (`q ≥ 2`): edge clauses `⋁_a x_{e,a}` (width `q`), pair clauses (width 2), vertex clauses
(width `deg v`). -/
theorem tseitin_width (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q]
    (o : SP362.Orient ι) (β : ι → ZMod q) (hq : 2 ≤ q) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∀ C ∈ SP362.tseitin G q o β, C.card ≤ max q Δ := by
  rintro C (⟨e, rfl⟩ | ⟨e, a, a', _, rfl⟩ | ⟨v, y, _, rfl⟩)
  · unfold SP362.edgePos
    refine card_image_le.trans ?_
    rw [card_univ, ZMod.card]
    exact le_max_left _ _
  · unfold SP362.edgePair
    refine (card_insert_le _ _).trans ?_
    rw [card_singleton]
    omega
  · unfold SP362.vertexCl
    refine card_image_le.trans ?_
    rw [SP362.card_incE (G := G) v]
    exact (hΔ v).trans (le_max_right _ _)

variable (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ) [NeZero q] (o : SP361.Orient ι)

/-- **Chain, `q ≥ 3`, any maximum degree `Δ`.** Under 361's spectral hypotheses, every
refutation of depth at most `d ≥ 1` and size `S` of the Tseitin CNF (any charge) in the system
of Section 2.2 satisfies `L < max(100 (p+1) a, a + max q Δ)`, `a = ((p−1)⌈4 log(4S+4)⌉)^d`, for
every prime `p ∤ q`. -/
theorem chain (hq : 3 ≤ q) (hG : G.Connected) (hn : 2 ≤ Fintype.card ι) (L : ℕ)
    (Ω : Finset (SP361.ELab G q)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361.HypBe G q L δF (SP361.toQ G q o x))
    (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (β : ι → ZMod q) {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) {Fr : Type}
    (R : SP363.Refutation p (SP362.tseitin G q (SP362B.toO o) β) Fr) (d : ℕ) (hd : 1 ≤ d)
    (hdepth : R.depth ≤ d) :
    L < max (100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d)
      (((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d + max q Δ) := by
  by_cases hL : q ≤ L ∧ Δ ≤ L
  · have : NeZero (q : ZMod p) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpq⟩
    obtain ⟨ω, hω⟩ :=
      HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) q
    have : CharP (AlgebraicClosure (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
    obtain ⟨E, hV, hU⟩ := SP362B.tseitin_local_eval G q o hq hG hn L Ω hδF hδ hcard hΩ hω β
      (le_refl L) hL.1 (fun v => (hΔ v).trans hL.2)
    exact prop32_width p (max q Δ) (tseitin_width G q (SP362B.toO o) β (by omega) hΔ) E hV hU R
      d hd hdepth
  · have : L < max q Δ := by
      rw [not_and_or] at hL
      rcases hL with h | h
      · exact lt_of_lt_of_le (Nat.lt_of_not_le h) (le_max_left _ _)
      · exact lt_of_lt_of_le (Nat.lt_of_not_le h) (le_max_right _ _)
    exact lt_of_lt_of_le (lt_of_lt_of_le this (Nat.le_add_left _ _)) (le_max_right _ _)

/-- **Chain, `q = 3`, maximum degree at most `3`: the paper's bound.** Under 361's spectral
hypotheses, every refutation of depth at most `d ≥ 1` and size `S` of the Tseitin CNF satisfies
`L < 100 (p + 1) ((p − 1) ⌈4 log(4S + 4)⌉)^d` for every prime `p ≠ 3`. -/
theorem chain_q3 (o : SP361.Orient ι) (hG : G.Connected)
    (hn : 2 ≤ Fintype.card ι) (L : ℕ)
    (Ω : Finset (SP361.ELab G 3)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * ((3 : ℕ) : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361.HypBe G 3 L δF (SP361.toQ G 3 o x))
    (p : ℕ) [Fact p.Prime] (hp3 : p ≠ 3) (β : ι → ZMod 3) (hΔ : ∀ v, G.degree v ≤ 3)
    {Fr : Type} (R : SP363.Refutation p (SP362.tseitin G 3 (SP362B.toO o) β) Fr) (d : ℕ)
    (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    L < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have hp := (Fact.out : p.Prime).two_le
  have hpq : ¬ p ∣ 3 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_three).1 h with h1 | h1 <;> omega
  have ha1 : 1 ≤ ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (tPar_pos R.size))
  by_cases hL : 3 ≤ L
  · have : NeZero ((3 : ℕ) : ZMod p) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpq⟩
    obtain ⟨ω, hω⟩ :=
      HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) 3
    have : CharP (AlgebraicClosure (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
    obtain ⟨E, hV, hU⟩ := SP362B.tseitin_local_eval G 3 o le_rfl hG hn L Ω hδF hδ hcard hΩ hω β
      (le_refl L) hL (fun v => (hΔ v).trans hL)
    exact prop32 p (fun C hC => (tseitin_width G 3 (SP362B.toO o) β (by norm_num) hΔ C hC).trans
      (by simp)) E hV hU R d hd hdepth
  · have h300 : 3 ≤ 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
      nlinarith
    omega

end SP363C

#print axioms SP363C.tseitin_width
#print axioms SP363C.chain
#print axioms SP363C.chain_q3

-- ===== END OF VERBATIM COPY OF 363 ChainTseitin.lean (sha256 5dc60883a3be368ec6210c9610a5cc9a0c0151a1b49a4a003bd4857ab2b3f9cc). Everything below is SP364. =====

/-! # SP364: stages A-E (and F) in one file: from HypGUE to the size bound for Tseitin on `G_b` -/

open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

private theorem wm__gh_jkivilin_536f7510_40 : True := trivial

noncomputable section

namespace SP364

open SP360C SP360P SP361
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## A1. Lemma 0 for a perturbation confined to the rows and columns of `I`

360's `lemma0` lets `A'` differ from `A` only inside `I × I`. Xiao's Lemma 5.1 changes whole rows
and columns of `I`. The proof uses only `A' = A` on `Iᶜ × Iᶜ`; these are the same statements with
that hypothesis. -/

theorem qf_agree_rc {A A' : Matrix ι ι ℂ} {I : Finset ι}
    (hAA : ∀ i j, i ∉ I → j ∉ I → A' i j = A i j) {x : ι → ℂ} (hx : ∀ i ∈ I, x i = 0) :
    qf A' x = qf A x := by
  unfold qf
  congr 1
  unfold dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ I
  · simp [hx i hi]
  · congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show A' i j * x j = A i j * x j
    by_cases hj : j ∈ I
    · simp [hx j hj]
    · rw [hAA i j hi hj]

theorem lemma0_rc {A A' : Matrix ι ι ℂ} (hA : A.IsHermitian) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    {L : ℕ}
    (hv1 : nsq v = 1) (hv : A.mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1) (hD : 0 ≤ Delta)
    (hlow : ∀ x : ι → ℂ, -Delta * nsq x ≤ qf A x)
    (hgap : ∀ x : ι → ℂ, qf A x ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2
      + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hmu : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    (hE : (2 * lam1 + Delta) * mu < lam1)
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, i ∉ I → j ∉ I → A' i j = A i j)
    {w : ι → ℂ} (hw : IsMaximiser (2 * L) A' w) :
    ∃ ω : ℂ, ω = alignPhase v I w ∧ ‖ω‖ = 1 ∧
      star v ⬝ᵥ del I (ω • w) = ((‖star v ⬝ᵥ del I (ω • w)‖ : ℝ) : ℂ) ∧
      lam1 * mass I w + (lam1 - lam2) *
        (nsq (del I (ω • w)) - ‖star v ⬝ᵥ del I (ω • w)‖ ^ 2)
        ≤ (2 * lam1 + Delta) * mu := by
  classical
  obtain ⟨hw1, hwmax⟩ := hw
  have hmu0 : 0 ≤ mu := le_trans (mass_nonneg ∅ v) (hmu ∅ (by simp))
  have hmu1 : mu < 1 := by nlinarith
  have hIc : I.card ≤ 4 * L := by omega
  have hmI : mass I v ≤ mu := hmu I hIc
  set c2 : ℝ := nsq (del I v) with hc2
  have hc2eq : c2 = 1 - mass I v := by rw [hc2, nsq_del, hv1]
  have hc2pos : 0 < c2 := by rw [hc2eq]; linarith
  have hc2le : c2 ≤ 1 := by rw [hc2eq]; linarith [mass_nonneg I v]
  set s : ℝ := Real.sqrt c2 with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hc2pos
  have hs2 : s ^ 2 = c2 := Real.sq_sqrt hc2pos.le
  set u : ι → ℂ := ((s⁻¹ : ℝ) : ℂ) • del I v with hu
  have hnorm_s : ‖((s⁻¹ : ℝ) : ℂ)‖ ^ 2 = c2⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, hs2]
  have hu1 : nsq u = 1 := by
    rw [hu, nsq_smul, hnorm_s, ← hc2]
    field_simp
  have hPhiu : lam1 - (2 * lam1 + Delta) * mu ≤ Phi (2 * L) A' u := by
    apply le_Phi
    intro J hJ
    have hcard : (I ∪ J).card ≤ 4 * L := by
      have := Finset.card_union_le I J; omega
    have hdel : del J u = ((s⁻¹ : ℝ) : ℂ) • del (I ∪ J) v := by rw [hu, del_smul, del_del]
    have hvan : ∀ i ∈ I, del J u i = 0 := by
      intro i hi
      rw [hdel]
      simp [del, hi]
    rw [qf_agree_rc hAA hvan, hdel, qf_smul, hnorm_s]
    have hbase := step1_del hA hv1 hv hlam hD hlow (I ∪ J) (hmu _ hcard)
    have hpos : 0 < lam1 - (2 * lam1 + Delta) * mu := by linarith
    have hge1 : 1 ≤ c2⁻¹ := by
      rw [one_le_inv₀ hc2pos]; exact hc2le
    nlinarith
  have hPhiw : lam1 - (2 * lam1 + Delta) * mu ≤ Phi (2 * L) A' w := le_trans hPhiu (hwmax u hu1)
  have key : ∀ ω : ℂ, ‖ω‖ = 1 →
      lam1 * mass I w + (lam1 - lam2) *
        (nsq (del I (ω • w)) - ‖star v ⬝ᵥ del I (ω • w)‖ ^ 2)
        ≤ (2 * lam1 + Delta) * mu := by
    intro ω hω
    have hPhiω : Phi (2 * L) A' (ω • w) = Phi (2 * L) A' w := Phi_smul _ _ ω hω w
    have h1 : Phi (2 * L) A' (ω • w) ≤ qf A' (del I (ω • w)) := Phi_le A' _ hI
    rw [qf_agree_rc hAA (del_vanish I _)] at h1
    have h2 := hgap (del I (ω • w))
    have hnorm : nsq (del I (ω • w)) = 1 - mass I w := by
      rw [del_smul, nsq_smul, hω, nsq_del, hw1]; ring
    rw [hnorm] at h2 ⊢
    nlinarith
  set z : ℂ := star v ⬝ᵥ del I w with hz
  by_cases hz0 : z = 0
  · refine ⟨1, by unfold alignPhase; rw [← hz, if_pos hz0], by simp, ?_, key 1 (by simp)⟩
    rw [one_smul, ← hz, hz0]; simp
  · have hzn : ‖z‖ ≠ 0 := by simpa using hz0
    set ω : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ) with hωdef
    have hω : ‖ω‖ = 1 := by
      rw [hωdef, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self hzn
    refine ⟨ω, by unfold alignPhase; rw [← hz, if_neg hz0], hω, ?_, key ω hω⟩
    have hval : star v ⬝ᵥ del I (ω • w) = ((‖z‖ : ℝ) : ℂ) := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_41
      rw [del_smul, dotProduct_smul, ← hz, smul_eq_mul, hωdef, div_mul_eq_mul_div,
        Complex.conj_mul']
      have hzc : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hzn
      field_simp
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_norm]

private theorem wm__gh_jkivilin_536f7510_41 : True := trivial

theorem lemma0_count_rc {A A' : Matrix ι ι ℂ} {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ} {L : ℕ}
    (S : Spectral A v lam1 lam2 Delta mu L) {ρ eps0 r : ℝ} (hρ1 : 1 ≤ ρ * lam1)
    (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, i ∉ I → j ∉ I → A' i j = A i j)
    {w : ι → ℂ} (hw : IsMaximiser (2 * L) A' w) :
    ∃ ω : ℂ, ω = alignPhase v I w ∧ ‖ω‖ = 1 ∧
      star v ⬝ᵥ del I (ω • w) = ((‖star v ⬝ᵥ del I (ω • w)‖ : ℝ) : ℂ) ∧
      ((univ.filter (fun i => i ∉ I ∧ eps0 ^ 2 ≤ ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) ∧
          ‖v i‖ * r ≤ ‖ω * w i - v i‖)).card : ℝ) * (eps0 ^ 2 * r ^ 2)
        ≤ (Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu)) := by
  obtain ⟨ω, hωeq, hω, hreal, hbound⟩ :=
    lemma0_rc S.herm S.unit S.eig S.pos S.deg S.low S.top S.flat S.small hI hAA hw
  refine ⟨ω, hωeq, hω, hreal, ?_⟩
  set x := del I (ω • w) with hx
  have ha : 0 ≤ mass I w := mass_nonneg I w
  have hnorm : nsq x = 1 - mass I w := by
    rw [hx, del_smul, nsq_smul, hω, nsq_del, hw.1]; ring
  have hd := dist_bound S.unit hnorm ha hreal
  have hb : 0 ≤ nsq x - ‖star v ⬝ᵥ x‖ ^ 2 := by
    have := cs v x; rw [S.unit] at this; linarith
  have hdist : nsq (x - v) ≤ ρ * ((2 * lam1 + Delta) * mu) := by
    have h1 : mass I w + 2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2)
        ≤ ρ * (lam1 * mass I w + (lam1 - lam2) * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2)) := by
      nlinarith [mul_nonneg ha (sub_nonneg.2 hρ1), mul_nonneg hb (sub_nonneg.2 hρ2)]
    have h2 := mul_le_mul_of_nonneg_left hbound hρ
    linarith
  have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hfc := far_count x v (univ.filter (fun i => i ∉ I ∧
      eps0 ^ 2 ≤ ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) ∧ ‖v i‖ * r ≤ ‖ω * w i - v i‖))
      (eps0 ^ 2 * r ^ 2) (Fintype.card ι : ℝ) hN (by
        intro i hi
        obtain ⟨hiI, hth, hs⟩ := (Finset.mem_filter.1 hi).2
        have hxi : x i = ω * w i := by simp [hx, del, hiI]
        rw [hxi]
        have h1 : (‖v i‖ * r) ^ 2 ≤ ‖ω * w i - v i‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hr) hs 2
        have h2 : eps0 ^ 2 * r ^ 2 ≤ ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) * r ^ 2 :=
          mul_le_mul_of_nonneg_right hth (sq_nonneg r)
        nlinarith [mul_le_mul_of_nonneg_right h1 hN])
  exact le_trans hfc (mul_le_mul_of_nonneg_left hdist hN)

theorem aligned_close_rc {A A' : Matrix ι ι ℂ} {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ} {L : ℕ}
    (S : Spectral A v lam1 lam2 Delta mu L) {ρ' : ℝ} (hρ1 : 1 ≤ ρ' * lam1)
    (hρ2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ : 0 ≤ ρ')
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, i ∉ I → j ∉ I → A' i j = A i j)
    {w : ι → ℂ} (hw : IsMaximiser (2 * L) A' w) :
    nsq (alignPhase v I w • w - v)
      ≤ 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) := by
  obtain ⟨ω, hωeq, hω, hreal, hbound⟩ :=
    lemma0_rc S.herm S.unit S.eig S.pos S.deg S.low S.top S.flat S.small hI hAA hw
  rw [← hωeq]
  set E0 := (2 * lam1 + Delta) * mu with hE0
  have hmI : mass I v ≤ mu := S.flat I (by omega)
  have hd := dist_whole S.unit hw.1 hω hmI hreal
  set a := mass I w with ha
  set b := nsq (del I (ω • w)) - ‖star v ⬝ᵥ del I (ω • w)‖ ^ 2 with hb
  have ha0 : 0 ≤ a := mass_nonneg I w
  have hnx : nsq (del I (ω • w)) = 1 - a := by
    rw [del_smul, nsq_smul, hω, nsq_del, hw.1]; ring
  have hb0 : 0 ≤ b := by
    have := cs v (del I (ω • w)); rw [S.unit] at this; rw [hb]; linarith
  have hg : 0 < lam1 - lam2 := by linarith [S.gap]
  have hmu0 : 0 ≤ mu := le_trans (mass_nonneg ∅ v) (S.flat ∅ (by simp))
  have hab : a + b ≤ ρ' * E0 := by
    have h1 : a + b ≤ ρ' * (lam1 * a + (lam1 - lam2) * b) := by
      nlinarith [mul_nonneg ha0 (sub_nonneg.2 hρ1), mul_nonneg hb0 (sub_nonneg.2 hρ2)]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hbound hρ)
  have ha1 : a ≤ E0 / lam1 := by
    rw [le_div_iff₀ S.pos]
    nlinarith [mul_nonneg hg.le hb0]
  have hsqrt : Real.sqrt (mu * a) ≤ Real.sqrt (mu * (E0 / lam1)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha1 hmu0)
  linarith

open Classical in
/-- **Theorem B, deterministic core, for a perturbation of the rows and columns of `I`**, for
`q ≥ 2`, with a general threshold `M` in condition (D) and in the conclusion. -/
theorem theoremB_core_rc {q : ℕ} (hq : 2 ≤ q) {A A' : Matrix ι ι ℂ} {v : ι → ℂ}
    {lam1 lam2 Delta mu : ℝ} {L : ℕ} (S : Spectral A v lam1 lam2 Delta mu L)
    {ρ eps0 β M : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ)
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q)
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, i ∉ I → j ∉ I → A' i j = A i j)
    {w0 w' : ι → ℂ} (hw0 : IsMaximiser (2 * L) A w0) (hw' : IsMaximiser (2 * L) A' w')
    (e : ι → ℂ) (he : ∀ i, e i ≠ 0) (γ : ℂ) (hγ : γ ≠ 0) (what0 what' : ι → ℂ)
    (hph' : ∃ (j : ℕ) (p : ℂ), p ≠ 0 ∧ |Complex.arg p| ≤ β / 2 ∧
        ∀ i, what' i = zeta q ^ j * p * (γ * (alignPhase v I w' * w' i)))
    (hph0 : ∃ (j : ℕ) (p : ℂ), p ≠ 0 ∧ |Complex.arg p| ≤ β / 2 ∧
        ∀ i, what0 i = zeta q ^ j * p * (γ * (alignPhase v ∅ w0 * w0 i)))
    (Bnd : Finset ι)
    (hBnd : ∀ i, i ∉ Bnd → ∃ k : ℕ,
      |Complex.arg (e i * (γ * v i) * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (Bnd.card : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ M) :
    ∃ t : ZMod q,
      ((univ.filter (fun i => ¬ ∃ k k' : ℕ,
          (e i * what0 i ≠ 0 ∧ |Complex.arg (e i * what0 i * (zeta q)⁻¹ ^ k)| < Real.pi / q) ∧
          (e i * what' i ≠ 0 ∧ |Complex.arg (e i * what' i * (zeta q)⁻¹ ^ k')| < Real.pi / q) ∧
          ((k' : ℕ) : ZMod q) - ((k : ℕ) : ZMod q) = t)).card : ℝ)
        ≤ M := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpiq : Real.pi / q ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hq2
  have hβ2 : β / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  set r : ℝ := Real.sin (β / 2) with hr
  have hrpos : 0 < r := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨ω', hω'eq, hω', hal', hc'⟩ :=
    lemma0_count_rc S hρ1 hρ2 hρ hrpos.le (eps0 := eps0) hI hAA hw'
  obtain ⟨ω0, hω0eq, hω0, hal0, hc0⟩ := lemma0_count_rc S hρ1 hρ2 hρ hrpos.le (eps0 := eps0)
    (I := ∅) (by simp) (fun i j _ _ => rfl) hw0
  obtain ⟨j', p', hp', harg', hwhat'⟩ := hph'
  obtain ⟨j0, p0, hp0, harg0, hwhat0⟩ := hph0
  rw [← hω'eq] at hwhat'
  rw [← hω0eq] at hwhat0
  have he2 : 0 < eps0 ^ 2 * r ^ 2 := by positivity
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set E : ℝ := N * (ρ * ((2 * lam1 + Delta) * mu)) with hE
  set Sm := univ.filter (fun i => ‖v i‖ ^ 2 * N < eps0 ^ 2) with hSm
  set D' := univ.filter (fun i => i ∉ I ∧ eps0 ^ 2 ≤ ‖v i‖ ^ 2 * N ∧
    ‖v i‖ * r ≤ ‖ω' * w' i - v i‖) with hD'
  set D0 := univ.filter (fun i => i ∉ (∅ : Finset ι) ∧ eps0 ^ 2 ≤ ‖v i‖ ^ 2 * N ∧
    ‖v i‖ * r ≤ ‖ω0 * w0 i - v i‖) with hD0
  have hD'c : (D'.card : ℝ) ≤ E / (eps0 ^ 2 * r ^ 2) := by rw [le_div_iff₀ he2]; exact hc'
  have hD0c : (D0.card : ℝ) ≤ E / (eps0 ^ 2 * r ^ 2) := by rw [le_div_iff₀ he2]; exact hc0
  refine ⟨((j' : ℕ) : ZMod q) - ((j0 : ℕ) : ZMod q), ?_⟩
  have round_one : ∀ (ω : ℂ) (w what : ι → ℂ) (j : ℕ) (p : ℂ), p ≠ 0 →
      |Complex.arg p| ≤ β / 2 → (∀ i, what i = zeta q ^ j * p * (γ * (ω * w i))) →
      ∀ (i : ι) (k : ℕ), v i ≠ 0 →
        |Complex.arg (e i * (γ * v i) * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β →
        ‖ω * w i - v i‖ < ‖v i‖ * r →
        e i * what i ≠ 0 ∧ |Complex.arg (e i * what i * (zeta q)⁻¹ ^ (k + j))| < Real.pi / q := by
    intro ω w what j p hp harg hwhat i k hvi hint hclose
    obtain ⟨hx, hargx⟩ := arg_close (by linarith) hβ2 hvi hclose
    have hz := zeta_ne_zero q
    have hfac : e i * what i * (zeta q)⁻¹ ^ (k + j)
        = (e i * (γ * v i) * (zeta q)⁻¹ ^ k) * p * (ω * w i / v i) := by
      rw [hwhat i, pow_add, inv_pow, inv_pow]
      field_simp
    have hne1 : e i * (γ * v i) * (zeta q)⁻¹ ^ k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (he i) (mul_ne_zero hγ hvi)) (pow_ne_zero _ (inv_ne_zero hz))
    have hne3 : ω * w i / v i ≠ 0 := div_ne_zero hx hvi
    have hpiq1 : Real.pi / q ≤ Real.pi := by linarith [Real.pi_pos]
    have h3 := arg_mul3 hne1 hp hne3 hint harg hargx (by linarith [Real.pi_pos])
    have hwne : e i * what i ≠ 0 := by
      intro h0
      have : e i * what i * (zeta q)⁻¹ ^ (k + j) = 0 := by rw [h0]; simp
      rw [hfac] at this
      exact (mul_ne_zero (mul_ne_zero hne1 hp) hne3) this
    refine ⟨hwne, ?_⟩
    rw [hfac]
    have : Real.pi / q - β + β / 2 + β / 2 = Real.pi / q := by ring
    linarith
  have hsub : univ.filter (fun i => ¬ ∃ k k' : ℕ,
      (e i * what0 i ≠ 0 ∧ |Complex.arg (e i * what0 i * (zeta q)⁻¹ ^ k)| < Real.pi / q) ∧
      (e i * what' i ≠ 0 ∧ |Complex.arg (e i * what' i * (zeta q)⁻¹ ^ k')| < Real.pi / q) ∧
      ((k' : ℕ) : ZMod q) - ((k : ℕ) : ZMod q) = ((j' : ℕ) : ZMod q) - ((j0 : ℕ) : ZMod q))
      ⊆ Sm ∪ Bnd ∪ I ∪ D' ∪ D0 := by
    intro i hi
    have hbad := (Finset.mem_filter.1 hi).2
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨hSmi, hBi⟩, hIi⟩, hD'i⟩, hD0i⟩ := hnot
    have hbig : eps0 ^ 2 ≤ ‖v i‖ ^ 2 * N := by
      by_contra h
      exact hSmi (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h⟩)
    have hvi : v i ≠ 0 := by
      intro h0
      rw [h0] at hbig
      simp at hbig
      nlinarith [pow_pos heps 2]
    obtain ⟨k, hk⟩ := hBnd i hBi
    have h1 : ‖ω' * w' i - v i‖ < ‖v i‖ * r := by
      by_contra h
      exact hD'i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hIi, hbig, not_lt.1 h⟩)
    have h2 : ‖ω0 * w0 i - v i‖ < ‖v i‖ * r := by
      by_contra h
      exact hD0i (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, hbig, not_lt.1 h⟩)
    apply hbad
    refine ⟨k + j0, k + j', round_one ω0 w0 what0 j0 p0 hp0 harg0 hwhat0 i k hvi hk h2,
      round_one ω' w' what' j' p' hp' harg' hwhat' i k hvi hk h1, ?_⟩
    push_cast; ring
  have hcard : ((univ.filter (fun i => ¬ ∃ k k' : ℕ,
      (e i * what0 i ≠ 0 ∧ |Complex.arg (e i * what0 i * (zeta q)⁻¹ ^ k)| < Real.pi / q) ∧
      (e i * what' i ≠ 0 ∧ |Complex.arg (e i * what' i * (zeta q)⁻¹ ^ k')| < Real.pi / q) ∧
      ((k' : ℕ) : ZMod q) - ((k : ℕ) : ZMod q) = ((j' : ℕ) : ZMod q) - ((j0 : ℕ) : ZMod q))).card
      : ℝ)
      ≤ (Sm.card : ℝ) + (Bnd.card : ℝ) + (I.card : ℝ) + (D'.card : ℝ) + (D0.card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Sm ∪ Bnd ∪ I ∪ D') D0
    have h3 := Finset.card_union_le (Sm ∪ Bnd ∪ I) D'
    have h4 := Finset.card_union_le (Sm ∪ Bnd) I
    have h5 := Finset.card_union_le Sm Bnd
    have : (univ.filter (fun i => ¬ ∃ k k' : ℕ,
        (e i * what0 i ≠ 0 ∧ |Complex.arg (e i * what0 i * (zeta q)⁻¹ ^ k)| < Real.pi / q) ∧
        (e i * what' i ≠ 0 ∧ |Complex.arg (e i * what' i * (zeta q)⁻¹ ^ k')| < Real.pi / q) ∧
        ((k' : ℕ) : ZMod q) - ((k : ℕ) : ZMod q) = ((j' : ℕ) : ZMod q) - ((j0 : ℕ) : ZMod q))).card
        ≤ Sm.card + Bnd.card + I.card + D'.card + D0.card := by omega
    exact_mod_cast this
  have hIr : (I.card : ℝ) ≤ 2 * L := by exact_mod_cast hI
  have : 2 * (E / (eps0 ^ 2 * r ^ 2)) = E / (eps0 ^ 2 * r ^ 2) + E / (eps0 ^ 2 * r ^ 2) := by ring
  linarith

/-! ## A2. The weighted matrix `A(h) = Z ∘ ζ^h` and its decoder -/

section Weighted

variable (q : ℕ) [NeZero q]

/-- Xiao's `A(h)` (Section 5.1): `Z i j * ζ^(h i j)` off the diagonal, `Z i i` on it. -/
def wAdj (Z : Matrix ι ι ℂ) (h : QLab ι q) : Matrix ι ι ℂ :=
  fun i j => if i = j then Z i i else Z i j * zp q (h i j)

theorem wAdj_herm {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) {h : QLab ι q} (hh : Anti q h) :
    (wAdj q Z h).IsHermitian := by
  have hZij : ∀ i j, star (Z j i) = Z i j := by
    intro i j
    have := congrFun (congrFun hZ i) j
    simpa [Matrix.conjTranspose_apply] using this
  ext i j
  show star (wAdj q Z h j i) = wAdj q Z h i j
  unfold wAdj
  by_cases hij : i = j
  · subst hij; simp only [ite_true]; exact hZij i i
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [hji, hij, ite_false]
    rw [star_mul', hZij i j, hh j i, zp_neg]
    simp

/-- (F2) for `A(h)`: `A(h + B^T g) = D_g A(h) D_g^*`. -/
theorem wAdj_gauge (Z : Matrix ι ι ℂ) (h : QLab ι q) (g : ι → ZMod q) (i j : ι) :
    wAdj q Z (addL q h (gaugeQ q g)) i j
      = zp q (g i) * wAdj q Z h i j * (starRingEnd ℂ) (zp q (g j)) := by
  unfold wAdj
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_42
    have h1 := zp_conj_mul q (g i)
    calc Z i i = Z i i * ((starRingEnd ℂ) (zp q (g i)) * zp q (g i)) := by rw [h1, mul_one]
      _ = zp q (g i) * Z i i * (starRingEnd ℂ) (zp q (g i)) := by ring
  · simp only [hij, ite_false, addL, gaugeQ]
    rw [sub_eq_add_neg, zp_add, zp_add, zp_neg]; ring

private theorem wm__gh_jkivilin_536f7510_42 : True := trivial

theorem qf_gaugeW (Z : Matrix ι ι ℂ) (h : QLab ι q) (g : ι → ZMod q) (x : ι → ℂ) :
    qf (wAdj q Z (addL q h (gaugeQ q g))) (flipQ q g x) = qf (wAdj q Z h) x := by
  unfold qf
  congr 1
  unfold dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show star (flipQ q g x) i * (wAdj q Z (addL q h (gaugeQ q g)) i j * flipQ q g x j)
    = star x i * (wAdj q Z h i j * x j)
  rw [wAdj_gauge]
  simp only [flipQ, Pi.star_apply, RCLike.star_def, map_mul]
  have h1 := zp_conj_mul q (g i)
  have h2 := zp_conj_mul q (g j)
  calc (starRingEnd ℂ) (zp q (g i)) * (starRingEnd ℂ) (x i) *
        (zp q (g i) * wAdj q Z h i j * (starRingEnd ℂ) (zp q (g j)) * (zp q (g j) * x j))
      = ((starRingEnd ℂ) (zp q (g i)) * zp q (g i)) * ((starRingEnd ℂ) (zp q (g j)) * zp q (g j))
          * ((starRingEnd ℂ) (x i) * (wAdj q Z h i j * x j)) := by ring
    _ = (starRingEnd ℂ) (x i) * (wAdj q Z h i j * x j) := by rw [h1, h2]; ring

theorem Phi_gaugeW (M : ℕ) (Z : Matrix ι ι ℂ) (h : QLab ι q) (g : ι → ZMod q) (w : ι → ℂ) :
    Phi M (wAdj q Z (addL q h (gaugeQ q g))) (flipQ q g w) = Phi M (wAdj q Z h) w := by
  unfold Phi
  congr 1
  funext J
  rw [del_flipQ, qf_gaugeW]

theorem isMaximiser_gaugeW {M : ℕ} {Z : Matrix ι ι ℂ} {h : QLab ι q} (g : ι → ZMod q)
    {w : ι → ℂ} (hw : IsMaximiser M (wAdj q Z h) w) :
    IsMaximiser M (wAdj q Z (addL q h (gaugeQ q g))) (flipQ q g w) := by
  refine ⟨by rw [nsq_flipQ]; exact hw.1, fun u hu => ?_⟩
  rw [Phi_gaugeW]
  have h1 : Phi M (wAdj q Z (addL q h (gaugeQ q g))) u
      = Phi M (wAdj q Z h) (flipQ q (fun i => -g i) u) := by
    conv_lhs => rw [← flipQ_neg_flipQ q g u]
    rw [Phi_gaugeW]
  rw [h1]
  exact hw.2 _ (by rw [nsq_flipQ]; exact hu)

/-- `A(h)` depends only on the off-diagonal values of `h`. -/
theorem wAdj_congr (Z : Matrix ι ι ℂ) {h h' : QLab ι q} (hh : ∀ i j, i ≠ j → h i j = h' i j) :
    wAdj q Z h = wAdj q Z h' := by
  funext i j
  unfold wAdj
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ite_false]; rw [hh i j hij]

/-- If `h'` agrees with `h` off the rows and columns of `I`, so do `A(h')` and `A(h)`. -/
theorem wAdj_agree (Z : Matrix ι ι ℂ) {h h' : QLab ι q} {I : Finset ι}
    (hh : ∀ i j, i ∉ I → j ∉ I → h' i j = h i j) :
    ∀ i j, i ∉ I → j ∉ I → wAdj q Z h' i j = wAdj q Z h i j := by
  intro i j hi hj
  unfold wAdj
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ite_false]; rw [hh i j hi hj]

/-- Gauge equivalence of arrays on the complete graph of centres. -/
def gaugeSetoidW : Setoid (QLab ι q) where
  r h h' := ∃ g : ι → ZMod q, ∀ i j, i ≠ j → h' i j = h i j + (g i - g j)
  iseqv := {
    refl := fun h => ⟨fun _ => 0, fun i j _ => by simp⟩
    symm := by
      rintro h h' ⟨g, hg⟩
      refine ⟨fun i => -g i, fun i j hij => ?_⟩
      rw [hg i j hij]; ring
    trans := by
      rintro h h' h'' ⟨g, hg⟩ ⟨g', hg'⟩
      refine ⟨fun i => g i + g' i, fun i j hij => ?_⟩
      rw [hg' i j hij, hg i j hij]; ring }

def repW (x : Quotient (gaugeSetoidW (ι := ι) q)) : QLab ι q := x.out

/-- The chosen maximiser of `A(rep)` with `2L` deletions, for each gauge class. -/
def wselW [Nonempty ι] (Z : Matrix ι ι ℂ) (L : ℕ) (x : Quotient (gaugeSetoidW (ι := ι) q)) :
    ι → ℂ :=
  Classical.choose (exists_maximiser (2 * L) (wAdj q Z (repW q x)))

theorem wselW_spec [Nonempty ι] (Z : Matrix ι ι ℂ) (L : ℕ)
    (x : Quotient (gaugeSetoidW (ι := ι) q)) :
    IsMaximiser (2 * L) (wAdj q Z (repW q x)) (wselW q Z L x) :=
  Classical.choose_spec (exists_maximiser (2 * L) (wAdj q Z (repW q x)))

theorem rep_relW (h : QLab ι q) : ∃ g : ι → ZMod q, ∀ i j, i ≠ j →
    h i j = repW q (Quotient.mk (gaugeSetoidW q) h) i j + (g i - g j) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (gaugeSetoidW q) h))

def gaugeOfW (h : QLab ι q) : ι → ZMod q := Classical.choose (rep_relW q h)

theorem gaugeOfW_spec (h : QLab ι q) : ∀ i j, i ≠ j →
    h i j = repW q (Quotient.mk (gaugeSetoidW q) h) i j + (gaugeOfW q h i - gaugeOfW q h j) :=
  Classical.choose_spec (rep_relW q h)

/-- The selected maximiser for every array: `D_g` applied to the chosen maximiser of the
representative (Xiao: "choose a representative and one maximizing line there. Extend by applying
`D_r`"). It depends on `Z` and `L` only, not on `(α, e)`. -/
def WselW [Nonempty ι] (Z : Matrix ι ι ℂ) (L : ℕ) (h : QLab ι q) : ι → ℂ :=
  flipQ q (gaugeOfW q h) (wselW q Z L (Quotient.mk (gaugeSetoidW q) h))

theorem WselW_max [Nonempty ι] (Z : Matrix ι ι ℂ) (L : ℕ) (h : QLab ι q) :
    IsMaximiser (2 * L) (wAdj q Z h) (WselW q Z L h) := by
  have hcong : wAdj q Z h = wAdj q Z
      (addL q (repW q (Quotient.mk (gaugeSetoidW q) h)) (gaugeQ q (gaugeOfW q h))) :=
    wAdj_congr q Z (fun i j hij => gaugeOfW_spec q h i j hij)
  rw [hcong]
  exact isMaximiser_gaugeW q _ (wselW_spec q Z L _)

/-- The decoder of Section 5.4 at the level of arrays: the phase of (B2), the rounding of (B3) at
the representative, the shift by the gauge (B4). -/
def wDecoder [Nonempty ι] (Z : Matrix ι ι ℂ) (L : ℕ) (α e : ι → ℂ) (h : QLab ι q) :
    ι → ZMod q :=
  fun i =>
    roundQ q (e i * (gammaSel q α (wselW q Z L (Quotient.mk (gaugeSetoidW q) h))
      * wselW q Z L (Quotient.mk (gaugeSetoidW q) h) i)) + gaugeOfW q h i

/-- The labels of `wDecoder` are read off the selected maximiser `WselW`, as in (B2)-(B3). -/
theorem wDecoder_label [Nonempty ι] (hq2 : 2 ≤ q) (Z : Matrix ι ι ℂ) (L : ℕ) (α e : ι → ℂ)
    (h : QLab ι q) :
    ∃ (γc : ℂ) (t : ZMod q), ‖γc‖ = 1 ∧
      (H q α (WselW q Z L h) ≠ 0 → ∃ b : ℝ, 0 < b ∧ γc ^ q * H q α (WselW q Z L h) = (b : ℂ)) ∧
      ∀ (i : ι) (k : ℕ), e i * (γc * WselW q Z L h i) ≠ 0 →
        |Complex.arg (e i * (γc * WselW q Z L h i) * (zeta q)⁻¹ ^ k)| < Real.pi / q →
        wDecoder q Z L α e h i = (k : ZMod q) + t := by
  set x := Quotient.mk (gaugeSetoidW q) h with hx
  set w := wselW q Z L x with hw
  set g := gaugeOfW q h with hg
  have hHW : H q α (WselW q Z L h) = H q α w := by
    unfold WselW; rw [← hx, ← hw, H_gauge]
  refine ⟨gammaSel q α w, 0, gammaSel_norm q α w, ?_, ?_⟩
  · intro hne
    rw [hHW] at hne ⊢
    exact gammaSel_pos q α w hne
  · intro i k hne hin
    have hWi : WselW q Z L h i = zp q (g i) * w i := rfl
    rw [hWi] at hne hin
    set z := e i * (gammaSel q α w * w i) with hz
    have hzne : z ≠ 0 := by
      intro h0
      apply hne
      have : e i * (gammaSel q α w * (zp q (g i) * w i)) = zp q (g i) * z := by rw [hz]; ring
      rw [this, h0, mul_zero]
    have hfac : z * (zeta q)⁻¹ ^ (k + (q - (g i).val))
        = e i * (gammaSel q α w * (zp q (g i) * w i)) * (zeta q)⁻¹ ^ k := by
      rw [pow_add, zinv_pow_sub, hz]; ring
    have hin' : |Complex.arg (z * (zeta q)⁻¹ ^ (k + (q - (g i).val)))| < Real.pi / q := by
      rw [hfac]; exact hin
    have hround := roundQ_eq q hq2 hzne hin'
    show roundQ q z + g i = (k : ZMod q) + 0
    rw [hround, Nat.cast_add, Nat.cast_sub (ZMod.val_lt (g i)).le, ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    ring

/-- **Equivariance at the level of arrays**: `s(h + (r_i - r_j)) = s(h) + r` up to a constant,
for every `Z`, `L`, `α`, `e`. On the complete graph of centres no connectivity argument is
needed: the gauge is determined up to a constant by the off-diagonal values. -/
theorem wDecoder_equivariant [Nonempty ι] (Z : Matrix ι ι ℂ) (L : ℕ) (α e : ι → ℂ)
    (h : QLab ι q) (r : ι → ZMod q) :
    ∃ t : ZMod q, ∀ i, wDecoder q Z L α e (addL q h (gaugeQ q r)) i
      = wDecoder q Z L α e h i + r i + t := by
  have hq : Quotient.mk (gaugeSetoidW q) (addL q h (gaugeQ q r))
      = Quotient.mk (gaugeSetoidW q) h :=
    Quotient.sound (show (gaugeSetoidW q).r _ _ from
      (gaugeSetoidW q).iseqv.symm ⟨r, fun i j _ => rfl⟩)
  have h1 := gaugeOfW_spec q (addL q h (gaugeQ q r))
  rw [hq] at h1
  have h0 := gaugeOfW_spec q h
  set g' := gaugeOfW q (addL q h (gaugeQ q r)) with hg'
  set g := gaugeOfW q h with hg
  have hd : ∀ i j, g' i - g i - r i = g' j - g j - r j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    have e1 := h1 i j hij
    have e0 := h0 i j hij
    simp only [addL, gaugeQ] at e1
    rw [e0] at e1
    linear_combination -e1
  obtain ⟨i0⟩ := ‹Nonempty ι›
  refine ⟨g' i0 - g i0 - r i0, fun i => ?_⟩
  have hconst := hd i i0
  unfold wDecoder
  rw [hq, ← hg', ← hg, ← hconst]
  ring

end Weighted


/-! ## A3. Goodness of an array for a family of row-and-column perturbations -/

section GoodW

variable (q : ℕ) [NeZero q]

open Classical in
/-- **Matrix-level `L`-goodness.** `h` is good for the decoder `s`, the family `hf t` (`t ∈ F`)
and the threshold `M` if every member moves the labels of `s`, up to one constant, on at most `M`
centres. The family is a parameter: the union bound runs over it, so it must be the family the
application needs (for `G_b`: the arrays `h(c + a)` with `a` on at most `L` edges), not all
changes of `L` rows and columns. -/
def WGood (M : ℝ) (s : QLab ι q → ι → ZMod q) (h : QLab ι q) {T : Type} (F : Finset T)
    (hf : T → QLab ι q) : Prop :=
  ∀ t ∈ F, ∃ c : ZMod q, ((univ.filter (fun i => s (hf t) i - s h i ≠ c)).card : ℝ) ≤ M

/-- The selected maximiser for `h'`, aligned to `v` with the phase of Lemma 0 for the set `I`. -/
def uSelW [Nonempty ι] (Z : Matrix ι ι ℂ) (L : ℕ) (v : ι → ℂ) (h' : QLab ι q) (I : Finset ι) :
    ι → ℂ :=
  alignPhase v I (WselW q Z L h') • WselW q Z L h'

open Classical in
/-- **Theorem B for `A(h)`, deterministic part.** For one fixed `(α, e)`: the event `E_H`
(`hH`), the event `E_U` over the family (`hU`, including the base member `h` itself with
`I = ∅`), the boundary set (`hBnd`) and condition (D) with threshold `M` (`hcond`). Each member
`hf t` agrees with `h` off the rows and columns of `If t`, `|If t| ≤ 2L`. Then `h` is good. -/
theorem theoremW_det [Nonempty ι] (hq : 2 ≤ q) {Z : Matrix ι ι ℂ} {L : ℕ} {α e : ι → ℂ}
    (he : ∀ i, e i ≠ 0) {h : QLab ι q} {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (S : Spectral (wAdj q Z h) v lam1 lam2 Delta mu L)
    {ρ eps0 β M : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ)
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q)
    {γ : ℂ} (hγ : ‖γ‖ = 1) {h0 : ℝ} (hh0 : 0 < h0) (hH : γ ^ q * H q α v = (h0 : ℂ))
    {T : Type} (F : Finset T) (hf : T → QLab ι q) (If : T → Finset ι)
    (hI : ∀ t ∈ F, (If t).card ≤ 2 * L)
    (hag : ∀ t ∈ F, ∀ i j, i ∉ If t → j ∉ If t → hf t i j = h i j)
    (hbase : ∃ t ∈ F, hf t = h ∧ If t = ∅)
    (hU : ∀ t ∈ F, ‖H q α (uSelW q Z L v (hf t) (If t)) - H q α v‖
        < ‖H q α v‖ * Real.sin (q * β / 2))
    (Bnd : Finset ι)
    (hBnd : ∀ i, i ∉ Bnd → ∃ k : ℕ,
      |Complex.arg (e i * (γ * v i) * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (Bnd.card : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ M) :
    WGood q M (wDecoder q Z L α e) h F hf := by
  classical
  intro t ht
  have hγne : γ ≠ 0 := fun h => by rw [h] at hγ; simp at hγ
  have hq1 : 1 ≤ q := by omega
  obtain ⟨γ0, t0, hγ0, hpos0, hlab0⟩ := wDecoder_label q hq Z L α e h
  obtain ⟨γ', t', hγ', hpos', hlab'⟩ := wDecoder_label q hq Z L α e (hf t)
  set w0 := WselW q Z L h with hw0def
  set w' := WselW q Z L (hf t) with hw'def
  have step3 : ∀ (I : Finset ι) (w : ι → ℂ) (γc : ℂ), ‖γc‖ = 1 →
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_43
      (H q α w ≠ 0 → ∃ b : ℝ, 0 < b ∧ γc ^ q * H q α w = (b : ℂ)) →
      ‖H q α (alignPhase v I w • w) - H q α v‖ < ‖H q α v‖ * Real.sin (q * β / 2) →
        ∃ (j : ℕ) (p : ℂ), p ≠ 0 ∧ |Complex.arg p| ≤ β / 2 ∧
          ∀ i, γc * w i = zeta q ^ j * p * (γ * (alignPhase v I w * w i)) := by
    intro I w γc hγc hposc hclose
    set ω := alignPhase v I w with hωdef
    have hω : ‖ω‖ = 1 := alignPhase_norm v I w
    have hωne : ω ≠ 0 := fun h => by rw [h] at hω; simp at hω
    have hHv : H q α v ≠ 0 := by
      intro h; rw [h] at hH; simp at hH
      exact hh0.ne' (by exact_mod_cast hH.symm)
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqβ : (q : ℝ) * β / 2 ≤ Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left hβ hqpos.le
      rw [mul_div_cancel₀ _ hqpos.ne'] at this; linarith
    obtain ⟨hHw, _⟩ := arg_close (δ := q * β / 2) (by positivity) hqβ hHv hclose
    have hHw0 : H q α w ≠ 0 := by
      intro h; apply hHw; rw [H_smul q α ω hω, h, mul_zero]
    obtain ⟨b, hb, hbeq⟩ := hposc hHw0
    have hnorm : ‖γc / ω‖ = 1 := by rw [norm_div, hγc, hω]; simp
    have hwb : (γc / ω) ^ q * H q α (ω • w) = (b : ℂ) := by
      rw [H_smul q α ω hω, div_pow, ← hbeq]; field_simp
    obtain ⟨j, p, hp, harg, heq⟩ :=
      phase_step hq1 hβ0 hβ hγ hnorm hh0 hb hH hwb hclose
    refine ⟨j, p, hp, harg, fun i => ?_⟩
    have : γc = zeta q ^ j * p * γ * ω := by
      rw [← heq]; field_simp
    rw [this]; ring
  have hph' := step3 (If t) w' γ' hγ' hpos' (hU t ht)
  obtain ⟨tb, htb, hfb, hIb⟩ := hbase
  have hph0 := step3 ∅ w0 γ0 hγ0 hpos0 (by
      have := hU tb htb
      unfold uSelW at this
      rw [hfb, hIb] at this
      exact this)
  obtain ⟨c, hcount⟩ := theoremB_core_rc hq S hρ1 hρ2 hρ heps hβ0 hβ (hI t ht)
    (wAdj_agree q Z (hag t ht)) (WselW_max q Z L h) (WselW_max q Z L (hf t)) e he γ hγne
    (fun i => γ0 * w0 i) (fun i => γ' * w' i) hph' hph0 Bnd hBnd hcond
  refine ⟨c + t' - t0, le_trans ?_ hcount⟩
  have hsub : univ.filter (fun i => wDecoder q Z L α e (hf t) i - wDecoder q Z L α e h i
        ≠ c + t' - t0)
      ⊆ univ.filter (fun i => ¬ ∃ k k' : ℕ,
        (e i * (γ0 * w0 i) ≠ 0 ∧
          |Complex.arg (e i * (γ0 * w0 i) * (zeta q)⁻¹ ^ k)| < Real.pi / q) ∧
        (e i * (γ' * w' i) ≠ 0 ∧
          |Complex.arg (e i * (γ' * w' i) * (zeta q)⁻¹ ^ k')| < Real.pi / q) ∧
        ((k' : ℕ) : ZMod q) - ((k : ℕ) : ZMod q) = c) := by
    intro i hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hgood => ?_⟩
    obtain ⟨k, k', ⟨hne0, hin0⟩, ⟨hne', hin'⟩, hkt⟩ := hgood
    apply (Finset.mem_filter.1 hi).2
    rw [hlab' i k' hne' hin', hlab0 i k hne0 hin0, ← hkt]; ring
  exact_mod_cast Finset.card_le_card hsub

/-! ## A4. The probability bound -/

/-- The three events of Theorem B for a finite family of vectors `u t` (`t ∈ S`): `E_H` with
threshold `h0`, `E_U` over the family, `E_B` with count bound `pt n`. Nothing about graphs. -/
def GoodEvW {T : Type} (S : Finset T) (u : T → ι → ℂ) (v : ι → ℂ) (h0 β pt : ℝ)
    (α e : ι → ℂ) : Prop :=
  h0 ≤ ‖H q α v‖ ∧
  (∀ t ∈ S, ‖H q α (u t) - H q α v‖ < h0 * Real.sin (q * β / 2)) ∧
  ((BndSet q α e v β).card : ℝ) < pt * (Fintype.card ι : ℝ)

open Classical in
/-- `prob_bound_gen` for `GoodEvW`: the complement of the three events has probability at most
`pH + pU + exp(-2 n t0^2)` (the proof is that of `prob_bound_gen`, with the family given
directly). -/
theorem prob_bound_ev {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (ee : Θ → ℂ) (hee : Measurable ee)
    (v : ι → ℂ) {h0 β p t0 pH pU : ℝ}
    (ht0 : 0 ≤ t0) (hpH : 0 ≤ pH) (hpU : 0 ≤ pU)
    (hSB : (gaussMeasure ι).real {x | ‖H q (alphaOf x) v‖ < h0} ≤ pH)
    {T : Type} (S : Finset T) (u : T → ι → ℂ)
    (hEU : (gaussMeasure ι).real {x | ∃ t ∈ S,
      h0 * Real.sin (q * β / 2) ≤ ‖H q (alphaOf x) (u t) - H q (alphaOf x) v‖} ≤ pU)
    (hARC : ∀ u : ℂ, ν.real {θ | ¬ ∃ k : ℕ,
      |Complex.arg (ee θ * u * (zeta q)⁻¹ ^ k)| ≤ Real.pi / q - β} ≤ p) :
    probB ν {ω | ¬ GoodEvW q S u v h0 β (p + t0) (alphaOf ω.1) (fun i => ee (ω.2 i))}
      ≤ ENNReal.ofReal (pH + pU + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) := by
  set μ := gaussMeasure ι with hμ
  set πν := Measure.pi (fun _ : ι => ν) with hπ
  set s := h0 * Real.sin (q * β / 2) with hs
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set A1 : Set (ι ⊕ ι → ℝ) := {x | ‖H q (alphaOf x) v‖ < h0} with hA1
  set A2 : Set (ι ⊕ ι → ℝ) :=
    {x | ∃ t ∈ S, s ≤ ‖H q (alphaOf x) (u t) - H q (alphaOf x) v‖} with hA2
  let bad : ι → (ι ⊕ ι → ℝ) × (ι → Θ) → Prop := fun i ω => ¬ ∃ k : ℕ,
    |Complex.arg (ee (ω.2 i) * (gammaExp q (alphaOf ω.1) v * v i) * (zeta q)⁻¹ ^ k)|
      ≤ Real.pi / q - β
  set B3 : Set ((ι ⊕ ι → ℝ) × (ι → Θ)) :=
    {ω | (p + t0) * n ≤ ∑ i, (if bad i ω then (1 : ℝ) else 0)} with hB3
  have hcardB : ∀ ω : (ι ⊕ ι → ℝ) × (ι → Θ),
      ((BndSet q (alphaOf ω.1) (fun i => ee (ω.2 i)) v β).card : ℝ)
        = ∑ i, (if bad i ω then (1 : ℝ) else 0) := by
    intro ω
    unfold BndSet
    rw [Finset.card_filter]
    push_cast
    rfl
  have hsub : {ω : (ι ⊕ ι → ℝ) × (ι → Θ) |
      ¬ GoodEvW q S u v h0 β (p + t0) (alphaOf ω.1) (fun i => ee (ω.2 i))}
      ⊆ (A1 ×ˢ Set.univ ∪ A2 ×ˢ Set.univ) ∪ B3 := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    apply hω
    refine ⟨not_lt.1 h1, ?_, ?_⟩
    · intro t ht
      by_contra hge
      exact h2 ⟨t, ht, not_lt.1 hge⟩
    · rw [hcardB ω]
      exact not_le.1 h3
  have hbadm : ∀ i, MeasurableSet {ω : (ι ⊕ ι → ℝ) × (ι → Θ) | bad i ω} := by
    intro i
    have hF : ∀ k : ℕ, Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) =>
        |Complex.arg (ee (ω.2 i) * (gammaExp q (alphaOf ω.1) v * v i) * (zeta q)⁻¹ ^ k)|) := by
      intro k
      have h1 : Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) => ee (ω.2 i)) :=
        hee.comp ((measurable_pi_apply i).comp measurable_snd)
      have h2 : Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) => gammaExp q (alphaOf ω.1) v) :=
        (measurable_gammaExp q v).comp measurable_fst
      exact (Complex.measurable_arg.comp ((h1.mul (h2.mul_const _)).mul_const _)).abs
    have : {ω : (ι ⊕ ι → ℝ) × (ι → Θ) | bad i ω}
        = ⋂ k : ℕ, {ω | Real.pi / q - β
          < |Complex.arg (ee (ω.2 i) * (gammaExp q (alphaOf ω.1) v * v i) * (zeta q)⁻¹ ^ k)|} := by
      ext ω
      simp only [bad, Set.mem_setOf_eq, Set.mem_iInter, not_exists, not_le]
    rw [this]
    exact MeasurableSet.iInter (fun k => measurableSet_lt measurable_const (hF k))
  have hB3m : MeasurableSet B3 := by
    have hsum : Measurable (fun ω : (ι ⊕ ι → ℝ) × (ι → Θ) =>
        ∑ i, (if bad i ω then (1 : ℝ) else 0)) :=
      Finset.measurable_sum _ (fun i _ =>
        Measurable.ite (hbadm i) measurable_const measurable_const)
    exact measurableSet_le measurable_const hsum
  have b1 : probB ν (A1 ×ˢ Set.univ) ≤ ENNReal.ofReal pH := by
    unfold probB
    rw [Measure.prod_prod, measure_univ, mul_one, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hSB
  have b2 : probB ν (A2 ×ˢ Set.univ) ≤ ENNReal.ofReal pU := by
    unfold probB
    rw [Measure.prod_prod, measure_univ, mul_one, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hEU
  have b3 : probB ν B3 ≤ ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) := by
    unfold probB
    refine le_trans (Measure.prod_apply_le hB3m) ?_
    have hsec : ∀ x : ι ⊕ ι → ℝ, πν (Prod.mk x ⁻¹' B3)
        ≤ ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) := by
      intro x
      let Bx : ι → Set Θ := fun i => {θ | ¬ ∃ k : ℕ,
        |Complex.arg (ee θ * (gammaExp q (alphaOf x) v * v i) * (zeta q)⁻¹ ^ k)|
          ≤ Real.pi / q - β}
      have hBxm : ∀ i, MeasurableSet (Bx i) := by
        intro i
        have : Bx i = ⋂ k : ℕ, {θ | Real.pi / q - β
            < |Complex.arg (ee θ * (gammaExp q (alphaOf x) v * v i) * (zeta q)⁻¹ ^ k)|} := by
          ext θ
          simp only [Bx, Set.mem_setOf_eq, Set.mem_iInter, not_exists, not_le]
        rw [this]
        exact MeasurableSet.iInter (fun k => measurableSet_lt measurable_const
          (Complex.measurable_arg.comp ((hee.mul_const _).mul_const _)).abs)
      have hct := count_tail (fun _ : ι => ν) Bx hBxm p t0
        (fun i => hARC (gammaExp q (alphaOf x) v * v i)) ht0
      have hseceq : Prod.mk x ⁻¹' B3 = {θ : ι → Θ | (p + t0) * (Fintype.card ι : ℝ)
          ≤ ∑ i, (Bx i).indicator (fun _ => (1 : ℝ)) (θ i)} := by
        ext θ
        simp only [Set.mem_preimage, hB3, Set.mem_setOf_eq, hn]
        have : ∀ i, (if bad i (x, θ) then (1 : ℝ) else 0)
            = (Bx i).indicator (fun _ => (1 : ℝ)) (θ i) := by
          intro i
          by_cases hb : bad i (x, θ)
          · rw [if_pos hb, Set.indicator_of_mem (show θ i ∈ Bx i from hb)]
          · rw [if_neg hb, Set.indicator_of_notMem (show θ i ∉ Bx i from hb)]
        rw [Finset.sum_congr rfl (fun i _ => this i)]
      rw [hseceq, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hct
    calc ∫⁻ x, πν (Prod.mk x ⁻¹' B3) ∂μ
        ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) ∂μ := lintegral_mono hsec
      _ = ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) := by
          rw [lintegral_const, measure_univ, mul_one]
  calc probB ν {ω | ¬ GoodEvW q S u v h0 β (p + t0) (alphaOf ω.1) (fun i => ee (ω.2 i))}
      ≤ probB ν ((A1 ×ˢ Set.univ ∪ A2 ×ˢ Set.univ) ∪ B3) := measure_mono hsub
    _ ≤ probB ν (A1 ×ˢ Set.univ) + probB ν (A2 ×ˢ Set.univ) + probB ν B3 :=
        le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal pH + ENNReal.ofReal pU + ENNReal.ofReal (Real.exp (-2 * n * t0 ^ 2)) :=
        add_le_add (add_le_add b1 b2) b3
    _ = ENNReal.ofReal (pH + pU + Real.exp (-2 * n * t0 ^ 2)) := by
        rw [ENNReal.ofReal_add (add_nonneg hpH hpU) (Real.exp_pos _).le,
          ENNReal.ofReal_add hpH hpU]

private theorem wm__gh_jkivilin_536f7510_43 : True := trivial

theorem sin_half_pos2 {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) :
    0 < Real.sin (q * β / 2) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqβ : (q : ℝ) * β ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_left hβ hqpos.le
    rwa [mul_div_cancel₀ _ hqpos.ne'] at this
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

open Classical in
/-- **Theorem B for `A(h)` with the exact Gaussian law (`q ≥ 2`).** `Z` Hermitian, `h`
antisymmetric, the spectral hypotheses on `A(h)`, the parameters as in 361's `theoremB_exact`,
condition (D) with threshold `M ≤ n/20`, and a finite family of arrays `hf t` (`t ∈ F`), each
agreeing with `h` off the rows and columns of a set `If t` of at most `2L` centres, containing `h`
itself with `If = ∅`. Over Gaussian `α` and offsets uniform on the circle:
`P*(h is not good) ≤ (1 - exp(-h0^2)) + #F · exp(-(h0 sin(qβ/2))^2 / ((1+2q)^2 η2))
  + exp(-2 n t0^2)`. -/
theorem theoremW_exact [Nonempty ι] (hq : 2 ≤ q) {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian)
    {L : ℕ} {h : QLab ι q} (hh : Anti q h) {v : ι → ℂ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : nsq v = 1) (hv : (wAdj q Z h).mulVec v = (lam1 : ℂ) • v) (hlam : 0 < lam1)
    (hD : 0 ≤ Delta) (hlow : ∀ x : ι → ℂ, -Delta * nsq x ≤ qf (wAdj q Z h) x)
    (htop : ∀ x : ι → ℂ, qf (wAdj q Z h) x
      ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ ρ' eps0 β h0 t0 η2 M : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2))
    (hρ : 0 ≤ ρ) (hρ'1 : 1 ≤ ρ' * lam1) (hρ'2 : 1 ≤ ρ' * (lam1 - lam2)) (hρ' : 0 ≤ ρ')
    (heps : 0 < eps0) (hβ0 : 0 < β) (hβ : β ≤ Real.pi / q) (hh0 : 0 < h0) (ht0 : 0 ≤ t0)
    (hη : 0 < η2)
    (hη2 : 2 * (ρ' * ((2 * lam1 + Delta) * mu))
        + 2 * Real.sqrt (mu * (((2 * lam1 + Delta) * mu) / lam1)) ≤ η2)
    (hM : M ≤ (Fintype.card ι : ℝ) / 20)
    (hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (q * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ M)
    {T : Type} (F : Finset T) (hf : T → QLab ι q) (If : T → Finset ι)
    (hI : ∀ t ∈ F, (If t).card ≤ 2 * L)
    (hag : ∀ t ∈ F, ∀ i j, i ∉ If t → j ∉ If t → hf t i j = h i j)
    (hbase : ∃ t ∈ F, hf t = h ∧ If t = ∅) :
    probB unifAngle {ω | ¬ WGood q M
        (wDecoder q Z L (alphaOf ω.1) (fun i => eOf (ω.2 i))) h F hf}
      ≤ ENNReal.ofReal ((1 - Real.exp (-h0 ^ 2)) + F.card *
          Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2 / ((1 + 2 * (q : ℝ)) ^ 2 * η2))
        + Real.exp (-2 * (Fintype.card ι : ℝ) * t0 ^ 2)) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hq1 : 1 ≤ q := by omega
  have hmu : 0 ≤ mu := le_trans (mass_nonneg ∅ v) (hflat ∅ (by simp))
  have hgap : lam2 < lam1 := by
    by_contra h
    have : lam1 - lam2 ≤ 0 := by linarith [not_lt.1 h]
    nlinarith
  have hpiq : Real.pi / q ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hq2
  have hsinb : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_44
  have hn0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ (q : ℝ) * β / Real.pi := by positivity
  have hcond20 : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + (q * β / Real.pi + t0) * (Fintype.card ι : ℝ) + 2 * L
        + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ (Fintype.card ι : ℝ) / 20 := le_trans hcond hM
  have Sp : Spectral (wAdj q Z h) v lam1 lam2 Delta mu L :=
    { herm := wAdj_herm q hZ hh, unit := hv1, eig := hv, pos := hlam, gap := hgap, deg := hD,
      low := hlow, top := htop, flat := hflat,
      small := small_of_condD hv1 hlam hD hmu hρ1 hρ heps
        (mul_nonneg (add_nonneg hp ht0) hn0) hsinb hcond20 }
  set u : T → ι → ℂ := fun t => uSelW q Z L v (hf t) (If t) with hu
  have hclose : ∀ t ∈ F, nsq (u t - v) ≤ η2 := by
    intro t ht
    exact le_trans (aligned_close_rc Sp hρ'1 hρ'2 hρ' (hI t ht)
      (wAdj_agree q Z (hag t ht)) (WselW_max q Z L (hf t))) hη2
  have hspos : 0 < h0 * Real.sin (q * β / 2) := mul_pos hh0 (sin_half_pos2 hq1 hβ0 hβ)
  have hEU := EU_union_exact q F u v hη hspos hclose
  have hexp : Real.exp (-h0 ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg h0])
  have hbound := prob_bound_ev q unifAngle eOf measurable_eOf v ht0 (by linarith)
    (by positivity) (small_ball_H_exact q v hv1 hh0.le).le F u hEU
    (fun u => arc_bound_q hq1 hβ0 hβ u)
  refine le_trans (measure_mono ?_) hbound
  intro ω hω hgood
  apply hω
  obtain ⟨hEH, hEU', hEB⟩ := hgood
  have hHpos : 0 < ‖H q (alphaOf ω.1) v‖ := lt_of_lt_of_le hh0 hEH
  have hsin : 0 ≤ Real.sin (q * β / 2) := (sin_half_pos2 hq1 hβ0 hβ).le
  refine theoremW_det q hq (fun i => eOf_ne_zero _) Sp hρ1 hρ2 hρ heps hβ0 hβ
    (gammaExp_norm q _ v) hHpos (gammaExp_pow q _ v) F hf If hI hag hbase ?_
    (BndSet q (alphaOf ω.1) (fun i => eOf (ω.2 i)) v β) ?_ ?_
  · intro t ht
    have h1 := hEU' t ht
    have h2 : h0 * Real.sin (q * β / 2) ≤ ‖H q (alphaOf ω.1) v‖ * Real.sin (q * β / 2) :=
      mul_le_mul_of_nonneg_right hEH hsin
    exact lt_of_lt_of_le h1 h2
  · intro i hi
    unfold BndSet at hi
    by_contra hno
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hno⟩)
  · linarith

end GoodW


/-! ## B. Xiao's graph `G_b` (Section 5.1) and the arrays `t(c)`, `h(c)` of (5.1)

Vertices `(i, k) ∈ [b] × [b]`, 0-indexed: path `i` is `(i,0) → (i,1) → … → (i,b-1)`, and for
`i ≠ j` the cross edge joins `(i, j)` and `(j, i)`. -/

section Gb

variable (b : ℕ)

/-- Adjacency of `G_b`: consecutive vertices of one path, or the cross pair `(i, j)`, `(j, i)`. -/
def gbAdj (x y : Fin b × Fin b) : Prop :=
  (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
  (x.1 ≠ y.1 ∧ x.2 = y.1 ∧ y.2 = x.1)

/-- **Xiao's graph `G_b`** (Section 5.1). -/
def Gb : SimpleGraph (Fin b × Fin b) where
  Adj := gbAdj b
  symm := ⟨by
    intro x y h
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr ⟨fun h => h1 h.symm, h3, h2⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨_, h2 | h2⟩ | ⟨h1, _, _⟩
    · omega
    · omega
    · exact h1 rfl⟩

private theorem wm__gh_jkivilin_536f7510_44 : True := trivial

instance : DecidableRel (Gb b).Adj := fun x y =>
  show Decidable (gbAdj b x y) by unfold gbAdj; infer_instance

theorem Gb_adj_iff (x y : Fin b × Fin b) :
    (Gb b).Adj x y ↔ (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
      (x.1 ≠ y.1 ∧ x.2 = y.1 ∧ y.2 = x.1) := Iff.rfl

theorem Gb_adj_path (i : Fin b) {k : ℕ} (hk : k + 1 < b) :
    (Gb b).Adj (i, ⟨k, by omega⟩) (i, ⟨k + 1, hk⟩) := Or.inl ⟨rfl, Or.inl rfl⟩

theorem Gb_adj_cross {i j : Fin b} (hij : i ≠ j) : (Gb b).Adj (i, j) (j, i) :=
  Or.inr ⟨hij, rfl, rfl⟩

/-- Xiao's orientation: path edges forward, cross edges from `(i, j)` to `(j, i)` for `i < j`.
It is the lexicographic order of the vertices. -/
def lexOrient : Orient (Fin b × Fin b) where
  r x y := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)
  dec := fun _ _ => inferInstance
  tourn := by
    intro x y hxy
    have hxy' : ¬ (x.1.val = y.1.val ∧ x.2.val = y.2.val) := by
      intro h; exact hxy (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    simp only [Fin.lt_def, Fin.ext_iff]
    omega

theorem lexOrient_path (i : Fin b) {k : ℕ} (hk : k + 1 < b) :
    (lexOrient b).r (i, ⟨k, by omega⟩) (i, ⟨k + 1, hk⟩) := by
  right; exact ⟨rfl, by simp [Fin.lt_def]⟩

theorem lexOrient_cross {i j : Fin b} (hij : i < j) : (lexOrient b).r (i, j) (j, i) :=
  Or.inl hij

theorem Gb_connected (hb : 1 ≤ b) : (Gb b).Connected := by
  have hpath : ∀ (i : Fin b) (k : ℕ) (hk : k < b),
      (Gb b).Reachable (i, ⟨0, by omega⟩) (i, ⟨k, hk⟩) := by
    intro i k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (Gb_adj_path b i hk).reachable
  have hroot : ∀ x : Fin b × Fin b, (Gb b).Reachable (⟨0, hb⟩, ⟨0, hb⟩) x := by
    rintro ⟨i, k⟩
    have h1 : (Gb b).Reachable (i, ⟨0, hb⟩) (i, k) := hpath i k.val k.isLt
    by_cases hi : i = ⟨0, hb⟩
    · subst hi; exact h1
    · have h2 : (Gb b).Reachable (⟨0, hb⟩, ⟨0, hb⟩) (⟨0, hb⟩, i) := hpath ⟨0, hb⟩ i.val i.isLt
      have h3 : (Gb b).Adj (⟨0, hb⟩, i) (i, ⟨0, hb⟩) :=
        Gb_adj_cross b (fun h => hi h.symm)
      exact h2.trans (h3.reachable.trans h1)
  have : Nonempty (Fin b × Fin b) := ⟨(⟨0, hb⟩, ⟨0, hb⟩)⟩
  exact ⟨fun x y => (hroot x).symm.trans (hroot y)⟩

/-- `G_b` has maximum degree at most `3`. -/
theorem Gb_degree (x : Fin b × Fin b) : (Gb b).degree x ≤ 3 := by
  classical
  set A := univ.filter (fun y : Fin b × Fin b => y.1 = x.1 ∧ y.2.val + 1 = x.2.val) with hA
  set B := univ.filter (fun y : Fin b × Fin b => y.1 = x.1 ∧ x.2.val + 1 = y.2.val) with hB
  have hA1 : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y hy z hz
    obtain ⟨_, hy1, hy2⟩ := Finset.mem_filter.1 hy
    obtain ⟨_, hz1, hz2⟩ := Finset.mem_filter.1 hz
    exact Prod.ext (hy1.trans hz1.symm) (Fin.ext (by omega))
  have hB1 : B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y hy z hz
    obtain ⟨_, hy1, hy2⟩ := Finset.mem_filter.1 hy
    obtain ⟨_, hz1, hz2⟩ := Finset.mem_filter.1 hz
    exact Prod.ext (hy1.trans hz1.symm) (Fin.ext (by omega))
  have hsub : (Gb b).neighborFinset x ⊆ A ∪ B ∪ {(x.2, x.1)} := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    rcases hy with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.symm, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.symm, h2⟩))
    · refine Finset.mem_union_right _ (Finset.mem_singleton.2 ?_)
      exact Prod.ext h2.symm h3
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans (Finset.card_union_le _ _) ?_
  have := Finset.card_union_le A B
  rw [Finset.card_singleton]
  omega

/-- `2m ≤ 3n`: the number of edges is at most `3 b^2 / 2` (it is `3 b (b - 1) / 2`). -/
theorem Gb_edges : 2 * (Gb b).edgeFinset.card ≤ 3 * b ^ 2 := by
  classical
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc ∑ x, (Gb b).degree x ≤ ∑ _x : Fin b × Fin b, 3 := Finset.sum_le_sum (fun x _ => Gb_degree b x)
    _ = 3 * b ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      ring

variable (q : ℕ) [NeZero q]

/-- The value of an ordered-pair labeling on the path edge `(i,k) → (i,k+1)`; `0` past the end. -/
def pe (cq : QLab (Fin b × Fin b) q) (i : Fin b) (k : ℕ) : ZMod q :=
  if h : k + 1 < b then cq (i, ⟨k, by omega⟩) (i, ⟨k + 1, h⟩) else 0

/-- **(5.1), the path potentials:** `t_{i,0} = 0`, `t_{i,k+1} = t_{i,k} - c_{(i,k) → (i,k+1)}`
(so `B^T t = c` on path edges). -/
def tPot (cq : QLab (Fin b × Fin b) q) (x : Fin b × Fin b) : ZMod q :=
  -∑ k ∈ Finset.range x.2.val, pe b q cq x.1 k

/-- **(5.1), the array:** `h_ij = c_{(i,j) → (j,i)} - t_{i,j} + t_{j,i}` for `i ≠ j`, `0` on the
diagonal. -/
def hQ (cq : QLab (Fin b × Fin b) q) : QLab (Fin b) q := fun i j =>
  if i = j then 0 else cq (i, j) (j, i) - tPot b q cq (i, j) + tPot b q cq (j, i)

theorem tPot_succ (cq : QLab (Fin b × Fin b) q) (i : Fin b) {k : ℕ} (hk : k + 1 < b) :
    tPot b q cq (i, ⟨k + 1, hk⟩) = tPot b q cq (i, ⟨k, by omega⟩)
      - cq (i, ⟨k, by omega⟩) (i, ⟨k + 1, hk⟩) := by
  unfold tPot
  simp only
  rw [Finset.sum_range_succ, pe, dif_pos hk]
  ring

theorem tPot_zero (cq : QLab (Fin b × Fin b) q) (i : Fin b) (h0 : 0 < b) :
    tPot b q cq (i, ⟨0, h0⟩) = 0 := by
  simp [tPot]

theorem hQ_anti {cq : QLab (Fin b × Fin b) q} (hc : Anti q cq) : Anti q (hQ b q cq) := by
  intro i j
  unfold hQ
  by_cases hij : i = j
  · simp [hij]
  · have hji : ¬ j = i := fun h => hij h.symm
    rw [if_neg hji, if_neg hij, hc (i, j) (j, i)]
    ring

theorem hQ_diag (cq : QLab (Fin b × Fin b) q) (i : Fin b) : hQ b q cq i i = 0 := by
  simp [hQ]

theorem pe_add (x y : QLab (Fin b × Fin b) q) (i : Fin b) (k : ℕ) :
    pe b q (addL q x y) i k = pe b q x i k + pe b q y i k := by
  unfold pe
  by_cases h : k + 1 < b
  · simp only [dif_pos h]; rfl
  · simp only [dif_neg h, add_zero]

theorem tPot_add (x y : QLab (Fin b × Fin b) q) (v : Fin b × Fin b) :
    tPot b q (addL q x y) v = tPot b q x v + tPot b q y v := by
  unfold tPot
  simp only [pe_add, Finset.sum_add_distrib]
  ring

theorem hQ_add (x y : QLab (Fin b × Fin b) q) :
    hQ b q (addL q x y) = addL q (hQ b q x) (hQ b q y) := by
  funext i j
  show hQ b q (addL q x y) i j = hQ b q x i j + hQ b q y i j
  unfold hQ
  by_cases hij : i = j
  · simp [hij]
  · simp only [if_neg hij, tPot_add]
    simp only [addL]
    ring

/-- `h` reads its argument only on edges of `G_b`. -/
theorem hQ_congr {x y : QLab (Fin b × Fin b) q}
    (hxy : ∀ u v, (Gb b).Adj u v → x u v = y u v) : hQ b q x = hQ b q y := by
  have hpe : ∀ i k, pe b q x i k = pe b q y i k := by
    intro i k
    unfold pe
    by_cases h : k + 1 < b
    · simp only [dif_pos h]; exact hxy _ _ (Gb_adj_path b i h)
    · simp only [dif_neg h]
  have ht : ∀ v, tPot b q x v = tPot b q y v := by
    intro v; unfold tPot; simp only [hpe]
  funext i j
  unfold hQ
  by_cases hij : i = j
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_45
  · simp [hij]
  · simp only [if_neg hij, ht, hxy _ _ (Gb_adj_cross b hij)]

/-- The first vertex of path `i`. -/
def first (i : Fin b) : Fin b × Fin b := (i, ⟨0, Fin.pos i⟩)

private theorem wm__gh_jkivilin_536f7510_45 : True := trivial

theorem tPot_gauge (g : Fin b × Fin b → ZMod q) (v : Fin b × Fin b) :
    tPot b q (gaugeQ q g) v = g v - g (first b v.1) := by
  obtain ⟨i, k⟩ := v
  set G : ℕ → ZMod q := fun l => if h : l < b then g (i, ⟨l, h⟩) else 0 with hG
  have hpe : ∀ l ∈ Finset.range k.val, pe b q (gaugeQ q g) i l = G l - G (l + 1) := by
    intro l hl
    have hl' : l + 1 < b := by
      have := Finset.mem_range.1 hl; have := k.isLt; omega
    rw [pe, dif_pos hl', hG]
    simp only [dif_pos hl', dif_pos (show l < b by omega), gaugeQ]
  unfold tPot
  simp only
  rw [Finset.sum_congr rfl hpe, Finset.sum_range_sub']
  simp only [hG, dif_pos k.isLt, dif_pos (Fin.pos i), first]
  ring

/-- **(i) of stage B at the level of arrays.** `h(c + B^T g) = h(c) + (r_i - r_j)` with
`r_i = g_{(i,0)}`, the value of `g` at the first vertex of path `i`. -/
theorem hQ_gauge (g : Fin b × Fin b → ZMod q) :
    hQ b q (gaugeQ q g) = gaugeQ q (fun i => g (first b i)) := by
  funext i j
  unfold hQ
  by_cases hij : i = j
  · simp [hij, gaugeQ]
  · rw [if_neg hij, tPot_gauge, tPot_gauge]
    simp only [gaugeQ]
    ring

/-! ### On edge labelings -/

/-- `t(c)` for an edge labeling, along Xiao's orientation. -/
def tOf (c : ELab (Gb b) q) : Fin b × Fin b → ZMod q := tPot b q (toQ (Gb b) q (lexOrient b) c)

/-- `h(c)` for an edge labeling. -/
def hOf (c : ELab (Gb b) q) : QLab (Fin b) q := hQ b q (toQ (Gb b) q (lexOrient b) c)

theorem hOf_anti (c : ELab (Gb b) q) : Anti q (hOf b q c) :=
  hQ_anti b q (toQ_anti _ q _ c)

theorem hOf_add (c a : ELab (Gb b) q) : hOf b q (c + a) = addL q (hOf b q c) (hOf b q a) := by
  unfold hOf; rw [toQ_add, hQ_add]

theorem tOf_add (c a : ELab (Gb b) q) (v : Fin b × Fin b) :
    tOf b q (c + a) v = tOf b q c v + tOf b q a v := by
  unfold tOf; rw [toQ_add, tPot_add]

/-- **(i) of stage B.** `c ↦ c + B^T g` changes `h` by `r_i - r_j`, `r = g` at the first
vertices, and `t` by `g - r`. -/
theorem hOf_cob (c : ELab (Gb b) q) (g : Fin b × Fin b → ZMod q) :
    hOf b q (c + cob (Gb b) q (lexOrient b) g)
      = addL q (hOf b q c) (gaugeQ q (fun i => g (first b i))) := by
  rw [hOf_add]
  congr 1
  unfold hOf
  rw [hQ_congr b q (fun u v huv => toQ_cob (Gb b) q (lexOrient b) g huv), hQ_gauge]

theorem tOf_cob (c : ELab (Gb b) q) (g : Fin b × Fin b → ZMod q) (v : Fin b × Fin b) :
    tOf b q (c + cob (Gb b) q (lexOrient b) g) v = tOf b q c v + (g v - g (first b v.1)) := by
  rw [tOf_add]
  congr 1
  have : tPot b q (toQ (Gb b) q (lexOrient b) (cob (Gb b) q (lexOrient b) g))
      = tPot b q (gaugeQ q g) := by
    funext w
    unfold tPot
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold pe
    by_cases hk : k + 1 < b
    · simp only [dif_pos hk]; exact toQ_cob (Gb b) q (lexOrient b) g (Gb_adj_path b w.1 hk)
    · simp only [dif_neg hk]
  unfold tOf
  rw [this, tPot_gauge]

/-- The centre of an edge: the path of a path edge, the smaller path of a cross edge. -/
def cen : Sym2 (Fin b × Fin b) → Fin b :=
  Sym2.lift ⟨fun x y => min x.1 y.1, fun x y => min_comm _ _⟩

/-- The centres touched by an edge labeling: `I(a)`. -/
def cenSet (a : ELab (Gb b) q) : Finset (Fin b) :=
  (esupp (Gb b) q a).image (fun e => cen b e.1)

theorem cenSet_card (a : ELab (Gb b) q) : (cenSet b q a).card ≤ (esupp (Gb b) q a).card :=
  Finset.card_image_le

theorem cenSet_zero : cenSet b q (0 : ELab (Gb b) q) = ∅ := by
  unfold cenSet esupp
  simp

theorem toQ_zero_of_cen {a : ELab (Gb b) q} {u v : Fin b × Fin b} (h : (Gb b).Adj u v)
    (hc : cen b s(u, v) ∉ cenSet b q a) : toQ (Gb b) q (lexOrient b) a u v = 0 := by
  have ha : a (edgeOf (Gb b) h) = 0 := by
    by_contra hne
    apply hc
    exact Finset.mem_image.2 ⟨edgeOf (Gb b) h,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩
  rw [toQ_adj _ q _ a h, ha]
  simp

theorem tOf_supp {a : ELab (Gb b) q} {i : Fin b} (hi : i ∉ cenSet b q a) (k : Fin b) :
    tOf b q a (i, k) = 0 := by
  unfold tOf tPot
  rw [neg_eq_zero]
  apply Finset.sum_eq_zero
  intro l _
  unfold pe
  by_cases hl : l + 1 < b
  · rw [dif_pos hl]
    apply toQ_zero_of_cen b q (Gb_adj_path b i hl)
    show min i i ∉ cenSet b q a
    rw [min_self]; exact hi
  · rw [dif_neg hl]

theorem hOf_supp {a : ELab (Gb b) q} {i j : Fin b} (hi : i ∉ cenSet b q a)
    (hj : j ∉ cenSet b q a) : hOf b q a i j = 0 := by
  unfold hOf hQ
  by_cases hij : i = j
  · rw [if_pos hij]
  · rw [if_neg hij]
    have h1 : toQ (Gb b) q (lexOrient b) a (i, j) (j, i) = 0 := by
      apply toQ_zero_of_cen b q (Gb_adj_cross b hij)
      show min i j ∉ cenSet b q a
      rcases min_choice i j with h | h <;> rw [h] <;> assumption
    have h2 := tOf_supp b q hi j
    have h3 := tOf_supp b q hj i
    unfold tOf at h2 h3
    rw [h1, h2, h3]; ring

/-- **(ii) of stage B.** A change of `c` on the edges of `a` changes `h` only in the rows and
columns of `I(a)`, `|I(a)| ≤ |supp a|`, and `t` only on the paths of `I(a)`. -/
theorem hOf_pert (c a : ELab (Gb b) q) :
    (cenSet b q a).card ≤ (esupp (Gb b) q a).card ∧
    (∀ i j, i ∉ cenSet b q a → j ∉ cenSet b q a → hOf b q (c + a) i j = hOf b q c i j) ∧
    (∀ i k, i ∉ cenSet b q a → tOf b q (c + a) (i, k) = tOf b q c (i, k)) := by
  refine ⟨cenSet_card b q a, fun i j hi hj => ?_, fun i k hi => ?_⟩
  · rw [hOf_add]; simp only [addL]; rw [hOf_supp b q hi hj, add_zero]
  · rw [tOf_add, tOf_supp b q hi k, add_zero]

/-- `c ↦ h(c)` as a group homomorphism. -/
def hHom : ELab (Gb b) q →+ QLab (Fin b) q where
  toFun := hOf b q
  map_zero' := by
    have := hOf_add b q 0 0
    simp only [add_zero] at this
    funext i j
    have h2 := congrFun (congrFun this i) j
    simp only [addL] at h2
    simpa using h2
  map_add' := fun c a => by rw [hOf_add]; rfl

/-- **(iii) of stage B, onto.** Every antisymmetric array with zero diagonal is some `h(c)`. -/
theorem hOf_surj {h : QLab (Fin b) q} (hh : Anti q h) (hd : ∀ i, h i i = 0) :
    ∃ c : ELab (Gb b) q, hOf b q c = h := by
  classical
  set cq : QLab (Fin b × Fin b) q := fun u v =>
    if u.1 ≠ v.1 ∧ u.2 = v.1 ∧ v.2 = u.1 then h u.1 v.1 else 0 with hcq
  have hanti : Anti q cq := by
    intro u v
    simp only [hcq]
    by_cases h1 : u.1 ≠ v.1 ∧ u.2 = v.1 ∧ v.2 = u.1
    · have h2 : v.1 ≠ u.1 ∧ v.2 = u.1 ∧ u.2 = v.1 := ⟨fun e => h1.1 e.symm, h1.2.2, h1.2.1⟩
      rw [if_pos h1, if_pos h2, hh]
    · have h2 : ¬ (v.1 ≠ u.1 ∧ v.2 = u.1 ∧ u.2 = v.1) := fun h2 =>
        h1 ⟨fun e => h2.1 e.symm, h2.2.2, h2.2.1⟩
      rw [if_neg h1, if_neg h2, neg_zero]
  refine ⟨ofQ (Gb b) q (lexOrient b) cq, ?_⟩
  unfold hOf
  rw [hQ_congr b q (fun u v huv => toQ_ofQ_adj (Gb b) q (lexOrient b) hanti huv)]
  have ht : ∀ v, tPot b q cq v = 0 := by
    intro v
    unfold tPot
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro l _
    unfold pe
    by_cases hl : l + 1 < b
    · rw [dif_pos hl]; simp [hcq]
    · rw [dif_neg hl]
  funext i j
  unfold hQ
  by_cases hij : i = j
  · rw [if_pos hij, hij, hd]
  · rw [if_neg hij, ht, ht]
    simp [hcq, hij]

open Classical in
/-- **(iii) of stage B.** Every antisymmetric array with zero diagonal has the same number of
preimages `c`. -/
theorem hOf_fibres {h h' : QLab (Fin b) q} (hh : Anti q h) (hd : ∀ i, h i i = 0)
    (hh' : Anti q h') (hd' : ∀ i, h' i i = 0) :
    (univ.filter (fun c : ELab (Gb b) q => hOf b q c = h)).card
      = (univ.filter (fun c : ELab (Gb b) q => hOf b q c = h')).card := by
  obtain ⟨c, hc⟩ := hOf_surj b q hh hd
  obtain ⟨c', hc'⟩ := hOf_surj b q hh' hd'
  exact AddMonoidHom.card_fiber_eq_of_mem_range (hHom b q) ⟨c, hc⟩ ⟨c', hc'⟩

end Gb


/-! ## C. The decoder on `G_b` (proof of Lemma 4.1) and its goodness -/

section DecoderGb

variable (b : ℕ) (q : ℕ) [NeZero q]

/-- **Xiao's decoder** (proof of Lemma 4.1): `s(c)_{i,k} = t(c)_{i,k} + a_i(h(c))`, with
`a = wDecoder` the rounded centre labels of Section 5.4 for the matrix `A(h(c))`. -/
def gbDecoder [Nonempty (Fin b)] (Z : Matrix (Fin b) (Fin b) ℂ) (L : ℕ) (α e : Fin b → ℂ) :
    ELab (Gb b) q → Fin b × Fin b → ZMod q :=
  fun c x => tOf b q c x + wDecoder q Z L α e (hOf b q c) x.1

/-- **(4.1) for Xiao's decoder**, for every `Z`, `L`, `α`, `e`. -/
theorem gbDecoder_equivariant [Nonempty (Fin b)] (Z : Matrix (Fin b) (Fin b) ℂ) (L : ℕ)
    (α e : Fin b → ℂ) : XEquiv (Gb b) q (lexOrient b) (gbDecoder b q Z L α e) := by
  intro c g
  obtain ⟨t, ht⟩ := wDecoder_equivariant q Z L α e (hOf b q c) (fun i => g (first b i))
  refine ⟨t, fun x => ?_⟩
  unfold gbDecoder
  rw [hOf_cob, tOf_cob, ht x.1]
  ring

open Classical in
/-- **Goodness transfer.** If the array `h(c)` is good at the matrix level, for the family
`h(c + a)`, `|supp a| ≤ L`, with threshold `M`, and `L + M ≤ b/20`, then `c` is `L`-good for
Xiao's decoder: the vertices whose label moves lie on the at most `L` paths of `I(a)` or on the at
most `M` paths whose centre label moves, `(L + M) b ≤ b^2/20 = n/20`. -/
theorem gb_good_of_W [Nonempty (Fin b)] {Z : Matrix (Fin b) (Fin b) ℂ} {L : ℕ}
    {α e : Fin b → ℂ} {c : ELab (Gb b) q} {M : ℝ} (hLM : (L : ℝ) + M ≤ b / 20)
    (hW : WGood q M (wDecoder q Z L α e) (hOf b q c) (EPert (Gb b) q L)
      (fun a => hOf b q (c + a))) :
    XGood (Gb b) q L (gbDecoder b q Z L α e) c := by
  intro a ha
  have haE : a ∈ EPert (Gb b) q L := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
  obtain ⟨t, ht⟩ := hW a haE
  set Bad := univ.filter (fun i => wDecoder q Z L α e (hOf b q (c + a)) i
    - wDecoder q Z L α e (hOf b q c) i ≠ t) with hBad
  set I := cenSet b q a with hI
  refine ⟨t, ?_⟩
  have hsub : univ.filter (fun x : Fin b × Fin b =>
      gbDecoder b q Z L α e (c + a) x - gbDecoder b q Z L α e c x ≠ t)
      ⊆ (I ∪ Bad) ×ˢ (univ : Finset (Fin b)) := by
    intro x hx
    refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_46
    apply (Finset.mem_filter.1 hx).2
    have h1 := (hOf_pert b q c a).2.2 x.1 x.2 hnot.1
    have h2 : wDecoder q Z L α e (hOf b q (c + a)) x.1 - wDecoder q Z L α e (hOf b q c) x.1
        = t := by
      by_contra hne
      exact hnot.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
    unfold gbDecoder
    rw [h1, ← h2]
    ring
  have hIc : (I.card : ℝ) ≤ L := by
    have := (hOf_pert b q c a).1
    exact_mod_cast this.trans ha
  have hcard : ((univ.filter (fun x : Fin b × Fin b =>
      gbDecoder b q Z L α e (c + a) x - gbDecoder b q Z L α e c x ≠ t)).card : ℝ)
      ≤ ((I.card : ℝ) + Bad.card) * b := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le I Bad
    have h3 : (univ.filter (fun x : Fin b × Fin b =>
        gbDecoder b q Z L α e (c + a) x - gbDecoder b q Z L α e c x ≠ t)).card
        ≤ (I.card + Bad.card) * b := le_trans h1 (Nat.mul_le_mul_right _ h2)
    exact_mod_cast h3
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast
  calc _ ≤ ((I.card : ℝ) + Bad.card) * b := hcard
    _ ≤ ((L : ℝ) + M) * b := mul_le_mul_of_nonneg_right (add_le_add hIc ht) hb0
    _ ≤ (b / 20) * b := mul_le_mul_of_nonneg_right hLM hb0
    _ = (b : ℝ) * b / 20 := by ring

/-- **The spectral event of (5.2)–(5.3)** for one Hermitian `b × b` matrix `A`, with explicit
thresholds: a unit eigenvector `v` with eigenvalue `λ1 ∈ [1, 4]` (`1 ≤ λ1`, `‖A‖ ≤ 4`); `A ≥ -4`
(the lower half of `‖A‖ ≤ 4`); the quadratic form at most `λ1` along `v` and `λ2` on its
orthogonal complement with `λ1 - λ2 ≥ gap` (top eigenvalue and spectral gap); every `4L`
coordinates of `v` carry mass at most `mu` (the first part of (5.3)); at most `K` coordinates
have `|v_i|^2 b < eps0^2` (the second part of (5.3)). No graph is mentioned. -/
def SpecEv (b L : ℕ) (gap mu eps0 : ℝ) (K : ℕ) (A : Matrix (Fin b) (Fin b) ℂ) : Prop :=
  ∃ (v : Fin b → ℂ) (lam1 lam2 : ℝ), nsq v = 1 ∧ A.mulVec v = (lam1 : ℂ) • v ∧
    1 ≤ lam1 ∧ lam1 ≤ 4 ∧ (∀ x : Fin b → ℂ, -4 * nsq x ≤ qf A x) ∧
    (∀ x : Fin b → ℂ, qf A x ≤ lam1 * ‖star v ⬝ᵥ x‖ ^ 2 + lam2 * (nsq x - ‖star v ⬝ᵥ x‖ ^ 2)) ∧
    gap ≤ lam1 - lam2 ∧
    (∀ J : Finset (Fin b), J.card ≤ 4 * L → mass J v ≤ mu) ∧
    (univ.filter (fun i => ‖v i‖ ^ 2 * (b : ℝ) < eps0 ^ 2)).card ≤ K

/-- The numeric conditions of Theorem B on `G_b`: condition (D) with threshold `b/20 - L`, and the
failure bound `(1 - e^{-h0^2}) + (1 + 2b^2(q-1))^L e^{-(h0 sin(qβ/2))^2/((1+2q)^2 η2)}
+ e^{-2b t0^2} ≤ δF` with `η2 = (24/gap + 8) mu`. They mention only numbers. -/
def GbNum (b q L : ℕ) (gap mu eps0 : ℝ) (K : ℕ) (β h0 t0 δF : ℝ) : Prop :=
  0 < gap ∧ gap ≤ 1 ∧ 0 < mu ∧ 0 < eps0 ∧ 0 < β ∧ β ≤ Real.pi / q ∧ 0 < h0 ∧ 0 ≤ t0 ∧
  (K : ℝ) + (q * β / Real.pi + t0) * b + 2 * L
      + 2 * (b * ((2 / gap) * (12 * mu)) / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
    ≤ b / 20 - L ∧
  (1 - Real.exp (-h0 ^ 2))
      + ((1 + 2 * b ^ 2 * (q - 1)) ^ L : ℕ) * Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2
          / ((1 + 2 * (q : ℝ)) ^ 2 * ((24 / gap + 8) * mu)))
      + Real.exp (-2 * b * t0 ^ 2) ≤ δF

private theorem wm__gh_jkivilin_536f7510_46 : True := trivial

theorem card_EPert_Gb (L : ℕ) :
    (EPert (Gb b) q L).card ≤ (1 + 2 * b ^ 2 * (q - 1)) ^ L := by
  refine le_trans (card_EPert (Gb b) q L) (Nat.pow_le_pow_left ?_ L)
  have h := Gb_edges b
  have : (Gb b).edgeFinset.card ≤ 2 * b ^ 2 := by omega
  have := Nat.mul_le_mul_right (q - 1) this
  omega

open Classical in
/-- **Lemma 5.2 + Lemma 4.1 for one labeling.** Fix a Hermitian `Z` and an edge labeling `c`
such that `A(h(c))` satisfies the spectral event. Over Gaussian `α` and offsets uniform on the
circle, the probability that `c` is not `L`-good for Xiao's decoder is at most `δF`. -/
theorem gb_prob [Nonempty (Fin b)] (hq : 2 ≤ q) {Z : Matrix (Fin b) (Fin b) ℂ}
    (hZ : Z.IsHermitian) {L : ℕ} {gap mu eps0 β h0 t0 δF : ℝ} {K : ℕ}
    (hN : GbNum b q L gap mu eps0 K β h0 t0 δF) {c : ELab (Gb b) q}
    (hS : SpecEv b L gap mu eps0 K (wAdj q Z (hOf b q c))) :
    probB unifAngle {ω | ¬ XGood (Gb b) q L
        (gbDecoder b q Z L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c}
      ≤ ENNReal.ofReal δF := by
  obtain ⟨hgap, hgap1, hmu, heps, hβ0, hβ, hh0, ht0, hcondN, hprobN⟩ := hN
  obtain ⟨v, lam1, lam2, hv1, hv, hl1, hl4, hlow, htop, hgapv, hflat, hsmall⟩ := hS
  have hb : (Fintype.card (Fin b) : ℝ) = b := by rw [Fintype.card_fin]
  have hlampos : 0 < lam1 := by linarith
  have hdgap : 0 < lam1 - lam2 := lt_of_lt_of_le hgap hgapv
  set ρ := 2 / gap with hρ
  set ρ' := 1 / gap with hρ'
  have hρ1 : 1 ≤ ρ * lam1 := by
    rw [hρ, div_mul_eq_mul_div, le_div_iff₀ hgap]; nlinarith
  have hρ2 : 2 ≤ ρ * (lam1 - lam2) := by
    rw [hρ, div_mul_eq_mul_div, le_div_iff₀ hgap]; nlinarith
  have hρ'1 : 1 ≤ ρ' * lam1 := by
    rw [hρ', div_mul_eq_mul_div, le_div_iff₀ hgap]; nlinarith
  have hρ'2 : 1 ≤ ρ' * (lam1 - lam2) := by
    rw [hρ', div_mul_eq_mul_div, le_div_iff₀ hgap]; nlinarith
  have hE : (2 * lam1 + 4) * mu ≤ 12 * mu := by nlinarith
  have hE0 : 0 ≤ (2 * lam1 + 4) * mu := by positivity
  set η2 := (24 / gap + 8) * mu with hη2def
  have hη : 0 < η2 := by positivity
  have hη2 : 2 * (ρ' * ((2 * lam1 + 4) * mu))
      + 2 * Real.sqrt (mu * (((2 * lam1 + 4) * mu) / lam1)) ≤ η2 := by
    have h1 : ρ' * ((2 * lam1 + 4) * mu) ≤ 12 * mu / gap := by
      rw [hρ', one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hE hgap.le
    have h2 : mu * (((2 * lam1 + 4) * mu) / lam1) ≤ (4 * mu) ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hlampos]
      nlinarith [mul_pos hmu hmu]
    have h3 : Real.sqrt (mu * (((2 * lam1 + 4) * mu) / lam1)) ≤ 4 * mu := by
      calc _ ≤ Real.sqrt ((4 * mu) ^ 2) := Real.sqrt_le_sqrt h2
        _ = 4 * mu := Real.sqrt_sq (by positivity)
    have h4 : 2 * (12 * mu / gap) = 24 / gap * mu := by ring
    have h5 : (24 / gap + 8) * mu = 24 / gap * mu + 8 * mu := by ring
    rw [hη2def, h5]
    linarith
  have hsinb : 0 < Real.sin (β / 2) := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have : β ≤ Real.pi / 2 := le_trans hβ
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hq2)
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  set M : ℝ := b / 20 - L with hMdef
  have hcond : ((univ.filter (fun i => ‖v i‖ ^ 2 * (Fintype.card (Fin b) : ℝ) < eps0 ^ 2)).card
        : ℝ)
        + (q * β / Real.pi + t0) * (Fintype.card (Fin b) : ℝ) + 2 * L
        + 2 * ((Fintype.card (Fin b) : ℝ) * (ρ * ((2 * lam1 + 4) * mu))
            / (eps0 ^ 2 * Real.sin (β / 2) ^ 2))
        ≤ M := by
    rw [hb]
    have hK : ((univ.filter (fun i => ‖v i‖ ^ 2 * (b : ℝ) < eps0 ^ 2)).card : ℝ) ≤ K := by
      exact_mod_cast hsmall
    have hden : 0 < eps0 ^ 2 * Real.sin (β / 2) ^ 2 := by positivity
    have hterm : (b : ℝ) * (ρ * ((2 * lam1 + 4) * mu)) / (eps0 ^ 2 * Real.sin (β / 2) ^ 2)
        ≤ b * ((2 / gap) * (12 * mu)) / (eps0 ^ 2 * Real.sin (β / 2) ^ 2) := by
      apply div_le_div_of_nonneg_right _ hden.le
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [hρ]
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    linarith
  have hM : M ≤ (Fintype.card (Fin b) : ℝ) / 20 := by
    rw [hb, hMdef]; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hW := theoremW_exact q hq hZ (h := hOf b q c) (hOf_anti b q c) hv1 hv hlampos
    (by norm_num : (0 : ℝ) ≤ 4) hlow htop hflat hρ1 hρ2 (by positivity) hρ'1 hρ'2
    (by positivity) heps hβ0 hβ hh0 ht0 hη hη2 hM hcond (EPert (Gb b) q L)
    (fun a => hOf b q (c + a)) (fun a => cenSet b q a)
    (fun a ha => by
      have h1 := (hOf_pert b q c a).1
      have h2 := (Finset.mem_filter.1 ha).2
      omega)
    (fun a _ i j hi hj => (hOf_pert b q c a).2.1 i j hi hj)
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        unfold esupp; simp⟩, by rw [add_zero], cenSet_zero b q⟩
  refine le_trans (measure_mono ?_) (le_trans hW (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hω hgood
    exact hω (gb_good_of_W b q (by rw [hMdef]; linarith) hgood)
  · rw [hb]
    have hcardE : ((EPert (Gb b) q L).card : ℝ) ≤ ((1 + 2 * b ^ 2 * (q - 1)) ^ L : ℕ) := by
      exact_mod_cast card_EPert_Gb b q L
    have hexp : 0 ≤ Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2
        / ((1 + 2 * (q : ℝ)) ^ 2 * η2)) := (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_right hcardE hexp
    rw [hη2def] at this ⊢
    linarith

end DecoderGb


/-! ## D. The Gaussian matrix of Section 5.1, invariance, and the averaging -/

section GUE

/-- Rotation of the plane by the complex number `u`: `(x, y) ↦ (re, im) of (x + iy) u`. -/
def rot2L (u : ℂ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (u.re • ContinuousLinearMap.fst ℝ ℝ ℝ - u.im • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (u.im • ContinuousLinearMap.fst ℝ ℝ ℝ + u.re • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem rot2L_apply (u : ℂ) (p : ℝ × ℝ) :
    rot2L u p = (u.re * p.1 - u.im * p.2, u.im * p.1 + u.re * p.2) := rfl

theorem charFunDual_real (μ : Measure ℝ) (L : StrongDual ℝ ℝ) :
    charFunDual μ L = charFun μ (L 1) := by
  rw [charFunDual_apply, charFun_apply_real]
  congr 1
  funext x
  congr 2
  have : L x = x * L 1 := by
    rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul, smul_eq_mul, mul_one]
  rw [this]; push_cast; ring

theorem charFunDual_gauss2 (s : ℝ≥0) (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ((gaussianReal 0 s).prod (gaussianReal 0 s)) L
      = Complex.exp (-(s * ((L (1, 0)) ^ 2 + (L (0, 1)) ^ 2) / 2 : ℝ)) := by
  rw [charFunDual_prod, charFunDual_real, charFunDual_real, charFun_gaussianReal,
    charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  push_cast
  ring

theorem L2_apply (L : StrongDual ℝ (ℝ × ℝ)) (a c : ℝ) :
    L (a, c) = a * L (1, 0) + c * L (0, 1) := by
  have : ((a, c) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Rotation invariance of the complex Gaussian.** A rotation of the plane preserves the law of
two independent `N(0, s)` coordinates. -/
theorem rot2_preserving (s : ℝ≥0) {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (rot2L u) ((gaussianReal 0 s).prod (gaussianReal 0 s))
      ((gaussianReal 0 s).prod (gaussianReal 0 s)) := by
  refine ⟨(rot2L u).continuous.measurable, ?_⟩
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_gauss2, charFunDual_gauss2]
  simp only [ContinuousLinearMap.comp_apply]
  have hn : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at h
    nlinarith
  have e1 : L (rot2L u (1, 0)) = u.re * L (1, 0) + u.im * L (0, 1) := by
    rw [rot2L_apply, L2_apply L (u.re * 1 - u.im * 0)]; ring
  have e2 : L (rot2L u (0, 1)) = -u.im * L (1, 0) + u.re * L (0, 1) := by
    rw [rot2L_apply, L2_apply L (u.re * 0 - u.im * 1)]; ring
  have key : L (rot2L u (1, 0)) ^ 2 + L (rot2L u (0, 1)) ^ 2 = L (1, 0) ^ 2 + L (0, 1) ^ 2 := by
    rw [e1, e2]
    have : (u.re * L (1, 0) + u.im * L (0, 1)) ^ 2 + (-u.im * L (1, 0) + u.re * L (0, 1)) ^ 2
        = (u.re ^ 2 + u.im ^ 2) * (L (1, 0) ^ 2 + L (0, 1) ^ 2) := by ring
    rw [this, hn, one_mul]
  rw [key]

variable (b : ℕ)

/-- Positions above the diagonal. -/
abbrev UP := {p : Fin b × Fin b // p.1 < p.2}

/-- The randomness of the matrix: diagonal entries, and real and imaginary parts above it. -/
abbrev Noise := (Fin b → ℝ) × (UP b → ℝ × ℝ)

/-- **The law of Section 5.1**: diagonal entries `X/√b` (variance `1/b`), entries above the
diagonal `(X + iY)/√(2b)` (real and imaginary parts of variance `1/(2b)`), all independent. -/
def gueMeasure : Measure (Noise b) :=
  (Measure.pi fun _ : Fin b => gaussianReal 0 (b : ℝ≥0)⁻¹).prod
    (Measure.pi fun _ : UP b =>
      (gaussianReal 0 (2 * b : ℝ≥0)⁻¹).prod (gaussianReal 0 (2 * b : ℝ≥0)⁻¹))

instance : IsProbabilityMeasure (gueMeasure b) := by
  unfold gueMeasure; infer_instance

/-- The Hermitian matrix of the noise: `Z_ij = x + iy` above the diagonal, `Z_ji = x - iy`,
`Z_ii` real. -/
def gueMat (ξ : Noise b) : Matrix (Fin b) (Fin b) ℂ := fun i j =>
  if h : i < j then ⟨(ξ.2 ⟨(i, j), h⟩).1, (ξ.2 ⟨(i, j), h⟩).2⟩
  else if h' : j < i then ⟨(ξ.2 ⟨(j, i), h'⟩).1, -(ξ.2 ⟨(j, i), h'⟩).2⟩
  else (ξ.1 i : ℂ)

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_47
/-- **The Gaussian matrix law of Section 5.1** on `b × b` complex matrices. -/
def gueLaw : Measure (Matrix (Fin b) (Fin b) ℂ) := (gueMeasure b).map (gueMat b)

private theorem wm__gh_jkivilin_536f7510_47 : True := trivial

theorem measurable_mk2 : Measurable (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
  have : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp
  rw [this]; fun_prop

theorem measurable_gueMat : Measurable (gueMat b) := by
  apply Measurable.of_eval_matrix
  intro i j
  unfold gueMat
  by_cases h : i < j
  · simp only [dif_pos h]
    exact measurable_mk2.comp ((measurable_pi_apply _).comp measurable_snd)
  · simp only [dif_neg h]
    by_cases h' : j < i
    · simp only [dif_pos h']
      have : Measurable (fun p : ℝ × ℝ => (⟨p.1, -p.2⟩ : ℂ)) :=
        measurable_mk2.comp (measurable_fst.prodMk measurable_snd.neg)
      exact this.comp ((measurable_pi_apply _).comp measurable_snd)
    · simp only [dif_neg h']
      exact Complex.measurable_ofReal.comp ((measurable_pi_apply _).comp measurable_fst)

instance : IsProbabilityMeasure (gueLaw b) := by
  unfold gueLaw
  infer_instance

theorem gueMat_herm (ξ : Noise b) : (gueMat b ξ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, gueMat]
  by_cases h : i < j
  · have h1 : ¬ j < i := lt_asymm h
    simp only [dif_pos h, dif_neg h1]
    apply Complex.ext <;> simp
  · by_cases h' : j < i
    · simp only [dif_neg h, dif_pos h']
      apply Complex.ext <;> simp
    · simp only [dif_neg h, dif_neg h']
      have : i = j := le_antisymm (not_lt.1 h') (not_lt.1 h)
      subst this
      simp

variable (q : ℕ) [NeZero q]

/-- The rotation of the noise by an array `h`: the pair above the diagonal at `(i, j)` is rotated
by `ζ^{h_ij}`. -/
def rotN (h : QLab (Fin b) q) (ξ : Noise b) : Noise b :=
  (ξ.1, fun p => rot2L (zp q (h p.1.1 p.1.2)) (ξ.2 p))

theorem rotN_preserving (h : QLab (Fin b) q) :
    MeasurePreserving (rotN b q h) (gueMeasure b) (gueMeasure b) := by
  have h2 : MeasurePreserving (fun (x : UP b → ℝ × ℝ) p => rot2L (zp q (h p.1.1 p.1.2)) (x p))
      (Measure.pi fun _ : UP b =>
        (gaussianReal 0 (2 * b : ℝ≥0)⁻¹).prod (gaussianReal 0 (2 * b : ℝ≥0)⁻¹))
      (Measure.pi fun _ : UP b =>
        (gaussianReal 0 (2 * b : ℝ≥0)⁻¹).prod (gaussianReal 0 (2 * b : ℝ≥0)⁻¹)) :=
    measurePreserving_pi _ _ (fun p => rot2_preserving _ (norm_zp q _))
  exact (MeasurePreserving.id _).prod h2

/-- **`A(h)` of the Gaussian matrix is the Gaussian matrix of the rotated noise.** -/
theorem wAdj_gueMat {h : QLab (Fin b) q} (hh : Anti q h) (ξ : Noise b) :
    wAdj q (gueMat b ξ) h = gueMat b (rotN b q h ξ) := by
  funext i j
  unfold wAdj gueMat rotN
  by_cases hij : i = j
  · subst hij; simp
  · simp only [if_neg hij]
    by_cases h1 : i < j
    · simp only [dif_pos h1, rot2L_apply]
      apply Complex.ext <;> simp <;> ring
    · have h2 : j < i := lt_of_le_of_ne (not_lt.1 h1) (fun e => hij e.symm)
      simp only [dif_neg h1, dif_pos h2, rot2L_apply]
      rw [hh j i, zp_neg]
      apply Complex.ext <;> simp <;> ring

/-- **`A(h)` has the law of the Gaussian matrix**, for every fixed antisymmetric `h`: for every
set `S` of matrices (measurable or not), `P(A(h) ∈ S) ≤ gueLaw(S)`. -/
theorem wAdj_law {h : QLab (Fin b) q} (hh : Anti q h) (S : Set (Matrix (Fin b) (Fin b) ℂ)) :
    gueMeasure b {ξ | wAdj q (gueMat b ξ) h ∈ S} ≤ gueLaw b S := by
  have hset : {ξ | wAdj q (gueMat b ξ) h ∈ S} = (gueMat b ∘ rotN b q h) ⁻¹' S := by
    ext ξ; simp [wAdj_gueMat b q hh]
  have hmeas : Measurable (gueMat b ∘ rotN b q h) :=
    (measurable_gueMat b).comp (rotN_preserving b q h).measurable
  rw [hset]
  refine le_trans (Measure.le_map_apply hmeas.aemeasurable S) (le_of_eq ?_)
  rw [← Measure.map_map (measurable_gueMat b) (rotN_preserving b q h).measurable,
    (rotN_preserving b q h).map_eq]
  rfl

/-- **HypGUE.** Under the Gaussian matrix law of Section 5.1, the spectral event `SpecEv` of
(5.2)–(5.3) fails with probability at most `δS`. One explicit event about one explicit measure on
`b × b` complex matrices; no graph, labeling or decoder. -/
def HypGUE (L : ℕ) (gap mu eps0 : ℝ) (K : ℕ) (δS : ℝ) : Prop :=
  gueLaw b {A | ¬ SpecEv b L gap mu eps0 K A} ≤ ENNReal.ofReal δS

theorem GbNum_δF {L : ℕ} {gap mu eps0 β h0 t0 δF : ℝ} {K : ℕ}
    (hN : GbNum b q L gap mu eps0 K β h0 t0 δF) : 0 ≤ δF := by
  obtain ⟨_, _, _, _, _, _, hh0, _, _, hprob⟩ := hN
  have h1 : 0 ≤ 1 - Real.exp (-h0 ^ 2) := by
    have : Real.exp (-h0 ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg h0])
    linarith
  have h2 : 0 ≤ ((1 + 2 * b ^ 2 * (q - 1)) ^ L : ℕ) * Real.exp (-(h0 * Real.sin (q * β / 2)) ^ 2
          / ((1 + 2 * (q : ℝ)) ^ 2 * ((24 / gap + 8) * mu))) := by positivity
  have h3 : 0 ≤ Real.exp (-2 * b * t0 ^ 2) := (Real.exp_pos _).le
  linarith

/-- Membership in a filter, for any decidability instance. -/
theorem mem_filter_any {X : Type*} {s : Finset X} {p : X → Prop} (inst : DecidablePred p) {x : X}
    (h1 : x ∈ s) (h2 : p x) : x ∈ @Finset.filter X p inst s :=
  Finset.mem_filter.2 ⟨h1, h2⟩

/-- The count of the two averaging steps: good, bad for the spectrum, bad for the rounding. -/
theorem cover_count {X : Type} [DecidableEq X] {U G B1 B2 Ω : Finset X} {δS δF : ℝ}
    (hcov : U ⊆ G ∪ B1 ∪ B2) (hB1 : (B1.card : ℝ) ≤ δS * U.card)
    (hB2 : (B2.card : ℝ) ≤ δF * Ω.card) (hΩ : Ω.card ≤ U.card) (hδF : 0 ≤ δF)
    (hδ : δS + δF ≤ 1 / 2) : (U.card : ℝ) ≤ 2 * G.card := by
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le (G ∪ B1) B2
  have h3 := Finset.card_union_le G B1
  have h4 : (U.card : ℝ) ≤ G.card + B1.card + B2.card := by exact_mod_cast (by omega :
    U.card ≤ G.card + B1.card + B2.card)
  have hΩr : (Ω.card : ℝ) ≤ U.card := by exact_mod_cast hΩ
  have hc0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hδ hc0
  have hm2 := mul_le_mul_of_nonneg_left hΩr hδF
  linarith

open Classical in
/-- **Stage D: the two averaging steps.** Under HypGUE and the numeric conditions with
`δS + δF ≤ 1/2`, there are a Hermitian `Z` (a value of the Gaussian matrix) and rounding
randomness `(α, θ)` such that Xiao's decoder satisfies (4.1) and at least half of all edge
labelings of `G_b` are `L`-good (4.2). -/
theorem gb_half [Nonempty (Fin b)] (hq : 2 ≤ q) {L : ℕ} {gap mu eps0 β h0 t0 δS δF : ℝ} {K : ℕ}
    (hG : HypGUE b L gap mu eps0 K δS) (hN : GbNum b q L gap mu eps0 K β h0 t0 δF)
    (hδS : 0 ≤ δS) (hδ : δS + δF ≤ 1 / 2) :
    ∃ (Z : Matrix (Fin b) (Fin b) ℂ) (α e : Fin b → ℂ), Z.IsHermitian ∧
      (∀ i, e i ≠ 0) ∧
      XEquiv (Gb b) q (lexOrient b) (gbDecoder b q Z L α e) ∧
      (Fintype.card (ELab (Gb b) q) : ℝ)
        ≤ 2 * ((univ.filter (fun c => XGood (Gb b) q L (gbDecoder b q Z L α e) c)).card : ℝ) := by
  have hδF := GbNum_δF b q hN
  obtain ⟨ξ, hξ⟩ := exists_point_few_bad (gueMeasure b) (univ : Finset (ELab (Gb b) q))
    (fun c => {ξ | wAdj q (gueMat b ξ) (hOf b q c) ∈ {A | ¬ SpecEv b L gap mu eps0 K A}}) hδS
    (fun c _ => le_trans (wAdj_law b q (hOf_anti b q c) _) hG)
  obtain ⟨ω, hω⟩ := exists_point_few_bad (probB (ι := Fin b) unifAngle)
    (univ.filter (fun c : ELab (Gb b) q =>
      SpecEv b L gap mu eps0 K (wAdj q (gueMat b ξ) (hOf b q c))))
    (fun c => {ω : (Fin b ⊕ Fin b → ℝ) × (Fin b → ℝ) | ¬ XGood (Gb b) q L
      (gbDecoder b q (gueMat b ξ) L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c}) hδF
    (fun c hc => gb_prob b q hq (gueMat_herm b ξ) hN (Finset.mem_filter.1 hc).2)
  refine ⟨gueMat b ξ, alphaOf ω.1, fun i => eOf (ω.2 i), gueMat_herm b ξ, fun i => eOf_ne_zero _,
    gbDecoder_equivariant b q _ L _ _, ?_⟩
  rw [← Finset.card_univ]
  refine cover_count ?_ hξ hω (Finset.card_le_card (Finset.subset_univ _)) hδF hδ
  intro c _
  by_cases hg : XGood (Gb b) q L
      (gbDecoder b q (gueMat b ξ) L (alphaOf ω.1) (fun i => eOf (ω.2 i))) c
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩))
  · by_cases hs : SpecEv b L gap mu eps0 K (wAdj q (gueMat b ξ) (hOf b q c))
    · exact Finset.mem_union_right _ (mem_filter_any _
        (mem_filter_any _ (Finset.mem_univ _) hs) hg)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_filter_any _ (Finset.mem_univ _) hs))

end GUE


/-! ## E. The chain on `G_b` -/

section ChainGb

/-- **Main theorem (stage E).** Let `q ∈ {2, 3}`, `b ≥ 2`, and let `HypGUE` hold for the
thresholds `(gap, mu, eps0, K)` with failure probability `δS`, the numeric conditions `GbNum`
hold with rounding failure `δF`, and `δS + δF ≤ 1/2`. Then for every prime `p ∤ q`, every
charge, every refutation of the Tseitin CNF mod `q` on `G_b` (Xiao's orientation) of depth at most
`d ≥ 1` and size `S` in the system of Section 2.2 satisfies
`L < 100 (p + 1) ((p - 1) ⌈4 log(4S + 4)⌉)^d`. -/
theorem gb_chain (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (b : ℕ) (hb : 2 ≤ b) (L : ℕ)
    {gap mu eps0 β h0 t0 δS δF : ℝ} {K : ℕ}
    (hGUE : HypGUE b L gap mu eps0 K δS) (hN : GbNum b q L gap mu eps0 K β h0 t0 δF)
    (hδS : 0 ≤ δS) (hδ : δS + δF ≤ 1 / 2)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (chg : Fin b × Fin b → ZMod q) {Fr : Type}
    (R : SP363.Refutation p (SP362.tseitin (Gb b) q (SP362B.toO (lexOrient b)) chg) Fr)
    (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    L < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have hp := (Fact.out : p.Prime).two_le
  have ha1 : 1 ≤ ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (SP363.tPar_pos R.size))
  by_cases hL : 3 ≤ L
  · have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
    obtain ⟨Z, α, e, _, _, hE, hH⟩ := gb_half b q hq2 hGUE hN hδS hδ
    have : NeZero ((q : ℕ) : ZMod p) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpq⟩
    obtain ⟨ω, hω⟩ :=
      HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) q
    have : CharP (AlgebraicClosure (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
    have hn : 2 ≤ Fintype.card (Fin b × Fin b) := by
      rw [Fintype.card_prod, Fintype.card_fin]; nlinarith
    rw [SP362B.filter_eq (Gb b) q L] at hH
    obtain ⟨E, hV, hU⟩ := SP362.lemma42 hn hω chg ((SP362B.XEquiv_iff (Gb b) q _ _).1 hE)
      (le_refl L) (le_trans hq3 hL) (fun v => (Gb_degree b v).trans hL) hH
    exact SP363.prop32 p (fun C hC => (SP363C.tseitin_width (Gb b) q (SP362B.toO (lexOrient b))
      chg hq2 (Gb_degree b) C hC).trans (by rw [max_eq_right hq3])) E hV hU R d hd hdepth
  · have h300 : 3 ≤ 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
      nlinarith
    omega

end ChainGb


/-! ## F. From eigenvalue statements and the Haar law of the top eigenvector to HypGUE -/

open scoped InnerProductSpace

section SpecLA
variable {n : Type} [Fintype n] [DecidableEq n]

theorem eig_coord {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n → ℂ) (j : n) :
    ⟪hA.eigenvectorBasis j, WithLp.toLp 2 x⟫_ℂ = star ⇑(hA.eigenvectorBasis j) ⬝ᵥ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem eig_expand {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n → ℂ) :
    x = ∑ j, (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ x) • ⇑(hA.eigenvectorBasis j) := by
  have h := (hA.eigenvectorBasis).sum_repr' (WithLp.toLp 2 x)
  have h2 := congrArg WithLp.ofLp h
  simp only [eig_coord] at h2
  calc x = _ := h2.symm
    _ = _ := by simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]

theorem eig_parseval {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n → ℂ) :
    ∑ j, ‖star ⇑(hA.eigenvectorBasis j) ⬝ᵥ x‖ ^ 2 = nsq x := by
  have h := (hA.eigenvectorBasis).sum_sq_norm_inner_right (WithLp.toLp 2 x)
  simp only [eig_coord] at h
  rw [h, EuclideanSpace.norm_sq_eq]
  rfl

theorem star_dot_swap (u x : n → ℂ) : star x ⬝ᵥ u = (starRingEnd ℂ) (star u ⬝ᵥ x) := by
  unfold dotProduct
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_comm]

theorem qf_eigen {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n → ℂ) :
    qf A x = ∑ j, hA.eigenvalues j * ‖star ⇑(hA.eigenvectorBasis j) ⬝ᵥ x‖ ^ 2 := by
  set c : n → ℂ := fun j => star ⇑(hA.eigenvectorBasis j) ⬝ᵥ x with hc
  have hAx : A *ᵥ x = ∑ j, (c j * (hA.eigenvalues j : ℂ)) • ⇑(hA.eigenvectorBasis j) := by
    conv_lhs => rw [eig_expand hA x]
    rw [Matrix.mulVec_sum]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_48
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, hc]
    ring
  unfold qf
  rw [hAx, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dotProduct_smul, smul_eq_mul, star_dot_swap]
  have : c j * (hA.eigenvalues j : ℂ) * (starRingEnd ℂ) (c j)
      = ((hA.eigenvalues j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm (c j), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [this, Complex.ofReal_re]

end SpecLA

section EigenEv

variable {b : ℕ}

/-- The enumeration under which Mathlib's `eigenvalues₀` (in decreasing order) index `Fin b`. -/
def eEnum (b : ℕ) : Fin (Fintype.card (Fin b)) ≃ Fin b :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

private theorem wm__gh_jkivilin_536f7510_48 : True := trivial

theorem eigenvalues_eEnum {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card (Fin b))) : hA.eigenvalues (eEnum b k) = hA.eigenvalues₀ k := by
  unfold Matrix.IsHermitian.eigenvalues eEnum
  rw [Equiv.symm_apply_apply]

/-- Position of the largest eigenvalue. -/
def kTop (hb : 2 ≤ b) : Fin (Fintype.card (Fin b)) := ⟨0, by rw [Fintype.card_fin]; omega⟩

/-- Position of the second largest eigenvalue. -/
def kSnd (hb : 2 ≤ b) : Fin (Fintype.card (Fin b)) := ⟨1, by rw [Fintype.card_fin]; omega⟩

/-- **(5.2), first two parts**: `λ1 ≥ 1` and `‖A‖op ≤ 4` (every eigenvalue in `[-4, 4]`). -/
def NormEv (hb : 2 ≤ b) (A : Matrix (Fin b) (Fin b) ℂ) : Prop :=
  ∃ hA : A.IsHermitian, 1 ≤ hA.eigenvalues₀ (kTop hb) ∧ ∀ i, |hA.eigenvalues i| ≤ 4

/-- **(5.2), third part**: `λ1 - λ2 ≥ gap`. -/
def GapEv (hb : 2 ≤ b) (gap : ℝ) (A : Matrix (Fin b) (Fin b) ℂ) : Prop :=
  ∃ hA : A.IsHermitian, gap ≤ hA.eigenvalues₀ (kTop hb) - hA.eigenvalues₀ (kSnd hb)

/-- Mathlib's unit eigenvector for the largest eigenvalue. -/
def topVec (hb : 2 ≤ b) {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian) : Fin b → ℂ :=
  ⇑(hA.eigenvectorBasis (eEnum b (kTop hb)))

/-- The moduli of the coordinates of the top eigenvector (`0` for a non-Hermitian matrix). When
the top eigenvalue is simple they do not depend on the choice of the eigenvector. -/
def topMod (hb : 2 ≤ b) (A : Matrix (Fin b) (Fin b) ℂ) : Fin b → ℝ :=
  if hA : A.IsHermitian then fun i => ‖topVec hb hA i‖ else 0

/-- **(5.3)** for a vector of moduli: every `4L` coordinates carry mass at most `mu`, at most `K`
coordinates have `m_i^2 b < eps0^2`. -/
def DelocM (L : ℕ) (mu eps0 : ℝ) (K : ℕ) (m : Fin b → ℝ) : Prop :=
  (∀ J : Finset (Fin b), J.card ≤ 4 * L → ∑ i ∈ J, m i ^ 2 ≤ mu) ∧
  (univ.filter (fun i => m i ^ 2 * (b : ℝ) < eps0 ^ 2)).card ≤ K

theorem eig_le_snd (hb : 2 ≤ b) {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian) (j : Fin b)
    (hj : j ≠ eEnum b (kTop hb)) : hA.eigenvalues j ≤ hA.eigenvalues₀ (kSnd hb) := by
  have hk : (eEnum b).symm j ≠ kTop hb := by
    intro h; apply hj; rw [← h, Equiv.apply_symm_apply]
  have hle : kSnd hb ≤ (eEnum b).symm j := by
    rw [Fin.le_def]
    have : ((eEnum b).symm j).val ≠ 0 := fun h => hk (Fin.ext h)
    show 1 ≤ ((eEnum b).symm j).val
    omega
  have := hA.eigenvalues₀_antitone hle
  rw [← eigenvalues_eEnum hA, Equiv.apply_symm_apply] at this
  exact this

/-- **The eigenvalue statements give the spectral event.** `NormEv`, `GapEv` and (5.3) for the
moduli of the top eigenvector imply `SpecEv` (deterministic, from the spectral theorem). -/
theorem specEv_of_eig (hb : 2 ≤ b) {L : ℕ} {gap mu eps0 : ℝ} {K : ℕ}
    {A : Matrix (Fin b) (Fin b) ℂ} (hN : NormEv hb A) (hG : GapEv hb gap A)
    (hD : DelocM L mu eps0 K (topMod hb A)) : SpecEv b L gap mu eps0 K A := by
  obtain ⟨hA, h1, h4⟩ := hN
  obtain ⟨_, hg⟩ := hG
  have hmod : topMod hb A = fun i => ‖topVec hb hA i‖ := by
    unfold topMod; rw [dif_pos hA]
  rw [hmod] at hD
  obtain ⟨hflat, hsmall⟩ := hD
  set j1 := eEnum b (kTop hb) with hj1
  set u := topVec hb hA with hu
  have hl1 : hA.eigenvalues j1 = hA.eigenvalues₀ (kTop hb) := eigenvalues_eEnum hA _
  refine ⟨u, hA.eigenvalues₀ (kTop hb), hA.eigenvalues₀ (kSnd hb), ?_, ?_, h1, ?_, ?_, ?_, hg,
    ?_, ?_⟩
  · have hn := (hA.eigenvectorBasis).orthonormal.1 j1
    have h2 := EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis j1)
    rw [hn, one_pow] at h2
    unfold nsq; rw [hu, topVec, ← h2]
  · rw [hu, topVec, hA.mulVec_eigenvectorBasis, ← hj1, hl1]
    funext i
    simp [Complex.real_smul]
  · have := h4 j1; rw [hl1] at this; exact (abs_le.1 this).2
  · intro x
    rw [qf_eigen hA x, ← eig_parseval hA x, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := (abs_le.1 (h4 j)).1
    nlinarith [sq_nonneg ‖star ⇑(hA.eigenvectorBasis j) ⬝ᵥ x‖]
  · intro x
    rw [qf_eigen hA x, ← eig_parseval hA x, ← Finset.add_sum_erase _ _ (Finset.mem_univ j1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
    have hrest : ∑ j ∈ univ.erase j1, hA.eigenvalues j * ‖star ⇑(hA.eigenvectorBasis j) ⬝ᵥ x‖ ^ 2
        ≤ hA.eigenvalues₀ (kSnd hb) * ∑ j ∈ univ.erase j1, ‖star ⇑(hA.eigenvectorBasis j) ⬝ᵥ x‖ ^ 2
        := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      exact mul_le_mul_of_nonneg_right (eig_le_snd hb hA j (Finset.ne_of_mem_erase hj))
        (sq_nonneg _)
    rw [hl1]
    have hu1 : star u ⬝ᵥ x = star ⇑(hA.eigenvectorBasis j1) ⬝ᵥ x := rfl
    rw [hu1]
    linarith
  · intro J hJ
    have := hflat J hJ
    unfold mass; exact this
  · exact hsmall

end EigenEv


section Deloc

variable (b : ℕ)

/-- The moduli of `α / ‖α‖` for the standard complex Gaussian vector `α` of 360. -/
def normMod (x : Fin b ⊕ Fin b → ℝ) : Fin b → ℝ :=
  fun i => ‖alphaOf x i‖ / Real.sqrt (nsq (alphaOf x))

theorem measurable_nsq_alpha : Measurable (fun x : Fin b ⊕ Fin b → ℝ => nsq (alphaOf x)) := by
  unfold nsq
  exact Finset.measurable_sum _ (fun j _ => ((measurable_alphaOf_apply j).norm).pow_const 2)

theorem measurable_normMod : Measurable (normMod b) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_alphaOf_apply i).norm.div (measurable_nsq_alpha b).sqrt

/-- The coordinates of `α` as pairs (real part, imaginary part). -/
def pairs (x : Fin b ⊕ Fin b → ℝ) : Fin b → ℝ × ℝ := fun i => (x (Sum.inl i), x (Sum.inr i))

theorem pairs_preserving : MeasurePreserving (pairs b) (gaussMeasure (Fin b))
    (Measure.pi fun _ : Fin b => (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) := by
  have h1 := measurePreserving_sumPiEquivProdPi (fun _ : Fin b ⊕ Fin b => gaussianReal 0 (1 / 2))
  have h2 := MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin b)
    (fun _ => gaussianReal 0 (1 / 2)) (fun _ => gaussianReal 0 (1 / 2)))
  have h3 := h2.comp h1
  convert h3 using 1
  · funext x i; rfl
  · rfl

/-- The disc of radius `r` in the plane. -/
def disc (r : ℝ) : Set (ℝ × ℝ) := {p | ‖(⟨p.1, p.2⟩ : ℂ)‖ < r}

theorem measurableSet_disc (r : ℝ) : MeasurableSet (disc r) :=
  measurableSet_lt measurable_mk2.norm measurable_const

theorem coord_tail (i : Fin b) {s : ℝ} (hs : 0 ≤ s) :
    (gaussMeasure (Fin b)).real {x | s ≤ ‖alphaOf x i‖} = Real.exp (-s ^ 2) := by
  have hy : ∑ j, ‖(Pi.single i (1 : ℂ) : Fin b → ℂ) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have h := complex_tail_exact (ι := Fin b) (Pi.single i 1) (by rw [hy]; norm_num) hs
  have hset : {ω : Fin b ⊕ Fin b → ℝ | s ≤ ‖∑ j, alphaOf ω j * (Pi.single i (1 : ℂ) : Fin b → ℂ) j‖}
      = {x | s ≤ ‖alphaOf x i‖} := by
    ext x
    simp [Pi.single_apply]
  rw [hset, hy, div_one] at h
  exact h

theorem coord_small (i : Fin b) {r : ℝ} (hr : 0 ≤ r) :
    (gaussMeasure (Fin b)).real {x | ‖alphaOf x i‖ < r} = 1 - Real.exp (-r ^ 2) := by
  have hm : MeasurableSet {x : Fin b ⊕ Fin b → ℝ | r ≤ ‖alphaOf x i‖} :=
    measurableSet_le measurable_const (measurable_alphaOf_apply i).norm
  have hc : {x : Fin b ⊕ Fin b → ℝ | ‖alphaOf x i‖ < r} = {x | r ≤ ‖alphaOf x i‖}ᶜ := by
    ext x; simp
  rw [hc, measureReal_compl hm, probReal_univ, coord_tail b i hr]

theorem pair_small (i : Fin b) {r : ℝ} (hr : 0 ≤ r) :
    ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).real (disc r)
      = 1 - Real.exp (-r ^ 2) := by
  have hp := (measurePreserving_eval (μ := fun _ : Fin b =>
    (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) i).comp (pairs_preserving b)
  rw [← hp.measureReal_preimage (measurableSet_disc r).nullMeasurableSet]
  exact coord_small b i hr

open Classical in
theorem count_small {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (gaussMeasure (Fin b)).real {x | (1 - Real.exp (-r ^ 2) + t) * b
        ≤ ((univ.filter (fun i => ‖alphaOf x i‖ < r)).card : ℝ)}
      ≤ Real.exp (-2 * b * t ^ 2) := by
  have hct := count_tail (fun _ : Fin b => (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)))
    (fun _ => disc r) (fun _ => measurableSet_disc r) (1 - Real.exp (-r ^ 2)) t
    (fun i => le_of_eq (pair_small b i hr)) ht
  rw [Fintype.card_fin] at hct
  have hS : MeasurableSet {y : Fin b → ℝ × ℝ | (1 - Real.exp (-r ^ 2) + t) * (b : ℝ)
      ≤ ∑ i, (disc r).indicator (fun _ => (1 : ℝ)) (y i)} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ =>
      (measurable_const.indicator (measurableSet_disc r)).comp (measurable_pi_apply i)))
  rw [← (pairs_preserving b).measureReal_preimage hS.nullMeasurableSet] at hct
  refine le_trans (le_of_eq ?_) hct
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  have : ∑ i, (disc r).indicator (fun _ => (1 : ℝ)) (pairs b x i)
      = ((univ.filter (fun i => ‖alphaOf x i‖ < r)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : ‖alphaOf x i‖ < r
    · rw [if_pos h, Set.indicator_of_mem (show pairs b x i ∈ disc r from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show pairs b x i ∉ disc r from h)]
  rw [this]

theorem max_tail {s : ℝ} (hs : 0 ≤ s) :
    (gaussMeasure (Fin b)).real {x | ∃ i, s ≤ ‖alphaOf x i‖} ≤ b * Real.exp (-s ^ 2) := by
  have hset : {x : Fin b ⊕ Fin b → ℝ | ∃ i, s ≤ ‖alphaOf x i‖}
      = ⋃ i ∈ (univ : Finset (Fin b)), {x | s ≤ ‖alphaOf x i‖} := by
    ext x; simp
  rw [hset]
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  simp only [coord_tail b _ hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- The numeric conditions of the delocalization estimate. -/
def DelocNum (b L : ℕ) (mu eps0 : ℝ) (K : ℕ) (r1 r2 t1 t3 : ℝ) : Prop :=
  0 < r1 ∧ 0 < r2 ∧ 0 ≤ t1 ∧ t1 < Real.exp (-r1 ^ 2) ∧ 0 ≤ t3 ∧ 0 ≤ eps0 ∧
  4 * L * r2 ^ 2 ≤ mu * (r1 ^ 2 * (Real.exp (-r1 ^ 2) - t1) * b) ∧
  (1 - Real.exp (-(eps0 * r2) ^ 2) + t3) * b ≤ K

/-- The failure probability of the delocalization estimate. -/
def delocBound (b : ℕ) (r2 t1 t3 : ℝ) : ℝ :=
  Real.exp (-2 * b * t1 ^ 2) + b * Real.exp (-r2 ^ 2) + Real.exp (-2 * b * t3 ^ 2)

open Classical in
/-- **(5.3) for `α / ‖α‖`**, with explicit failure probability: with probability at least
`1 - delocBound`, every `4L` coordinates of `α/‖α‖` carry mass at most `mu`, and at most `K`
coordinates have squared modulus below `eps0^2 / b`. Proof: at most `(1 - e^{-r1^2} + t1) b`
coordinates have `|α_i| < r1` (Hoeffding), so `‖α‖^2 > r1^2 (e^{-r1^2} - t1) b`; all
`|α_i| < r2` (Gaussian tail and a union bound); at most `(1 - e^{-(eps0 r2)^2} + t3) b`
coordinates have `|α_i| < eps0 r2` (Hoeffding). -/
theorem deloc_prob (hb : 1 ≤ b) {L : ℕ} {mu eps0 : ℝ} {K : ℕ} {r1 r2 t1 t3 : ℝ}
    (hN : DelocNum b L mu eps0 K r1 r2 t1 t3) :
    gaussMeasure (Fin b) {x | ¬ DelocM L mu eps0 K (normMod b x)}
      ≤ ENNReal.ofReal (delocBound b r2 t1 t3) := by
  obtain ⟨hr1, hr2, ht1, ht1e, ht3, heps, hmu, hK⟩ := hN
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_49
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  set e1 := Real.exp (-r1 ^ 2) with he1
  set B1 := {x : Fin b ⊕ Fin b → ℝ | (1 - e1 + t1) * b
    ≤ ((univ.filter (fun i => ‖alphaOf x i‖ < r1)).card : ℝ)} with hB1
  set B2 := {x : Fin b ⊕ Fin b → ℝ | ∃ i, r2 ≤ ‖alphaOf x i‖} with hB2
  set B3 := {x : Fin b ⊕ Fin b → ℝ | (1 - Real.exp (-(eps0 * r2) ^ 2) + t3) * b
    ≤ ((univ.filter (fun i => ‖alphaOf x i‖ < eps0 * r2)).card : ℝ)} with hB3
  have hc0 : 0 < r1 ^ 2 * (e1 - t1) * b := by
    have : 0 < e1 - t1 := by linarith
    positivity
  have hmu0 : 0 ≤ mu := by
    by_contra h
    have : mu * (r1 ^ 2 * (e1 - t1) * b) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) hc0
    nlinarith [sq_nonneg r2, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hsub : {x | ¬ DelocM L mu eps0 K (normMod b x)} ⊆ B1 ∪ B2 ∪ B3 := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨n1, n2⟩, n3⟩ := hnot
    apply hx
    set α := alphaOf x with hα
    have n1' : ((univ.filter (fun i => ‖α i‖ < r1)).card : ℝ) < (1 - e1 + t1) * b := by
      by_contra h; exact n1 (not_lt.1 h)
    have n2' : ∀ i, ‖α i‖ < r2 := by
      intro i; by_contra h; exact n2 ⟨i, not_lt.1 h⟩
    have n3' : ((univ.filter (fun i => ‖α i‖ < eps0 * r2)).card : ℝ)
        < (1 - Real.exp (-(eps0 * r2) ^ 2) + t3) * b := by
      by_contra h; exact n3 (not_lt.1 h)
    set N2 := nsq α with hN2
    have hlow : r1 ^ 2 * (e1 - t1) * b < N2 := by
      have h1 : ∑ i, (if ‖α i‖ < r1 then (0 : ℝ) else r1 ^ 2) ≤ N2 := by
        unfold N2 nsq
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases h : ‖α i‖ < r1
        · rw [if_pos h]; positivity
        · rw [if_neg h]
          have : r1 ≤ ‖α i‖ := not_lt.1 h
          nlinarith
      have h2 : ∑ i, (if ‖α i‖ < r1 then (0 : ℝ) else r1 ^ 2)
          = r1 ^ 2 * (univ.filter (fun i => ¬ ‖α i‖ < r1)).card := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      have h3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin b)))
        (fun i => ‖α i‖ < r1)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      have h4 : ((univ.filter (fun i => ¬ ‖α i‖ < r1)).card : ℝ)
          = b - (univ.filter (fun i => ‖α i‖ < r1)).card := by
        have : ((univ.filter (fun i => ‖α i‖ < r1)).card : ℝ)
            + (univ.filter (fun i => ¬ ‖α i‖ < r1)).card = b := by exact_mod_cast h3
        linarith
      rw [h2, h4] at h1
      have hr1sq : 0 < r1 ^ 2 := by positivity
      nlinarith
    have hN2pos : 0 < N2 := lt_of_le_of_lt hc0.le hlow
    have hup : N2 < b * r2 ^ 2 := by
      have hne : (univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
      have := Finset.sum_lt_sum_of_nonempty hne (fun i _ => (show ‖α i‖ ^ 2 < r2 ^ 2 from by
        have := n2' i
        have h0 := norm_nonneg (α i)
        nlinarith))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : ∀ i, normMod b x i ^ 2 = ‖α i‖ ^ 2 / N2 := by
      intro i
      unfold normMod
      rw [div_pow, Real.sq_sqrt hN2pos.le]
    refine ⟨fun J hJ => ?_, ?_⟩
    · simp only [hsq]
      rw [← Finset.sum_div, div_le_iff₀ hN2pos]
      have h1 : ∑ i ∈ J, ‖α i‖ ^ 2 ≤ J.card * r2 ^ 2 := by
        have := Finset.sum_le_sum (s := J) (fun i _ => (show ‖α i‖ ^ 2 ≤ r2 ^ 2 from by
          have := n2' i
          have h0 := norm_nonneg (α i)
          nlinarith))
        rw [Finset.sum_const, nsmul_eq_mul] at this
        exact this
      have h2 : (J.card : ℝ) * r2 ^ 2 ≤ 4 * L * r2 ^ 2 := by
        have : (J.card : ℝ) ≤ 4 * L := by exact_mod_cast hJ
        nlinarith [sq_nonneg r2]
      have h3 : mu * (r1 ^ 2 * (e1 - t1) * b) ≤ mu * N2 :=
        mul_le_mul_of_nonneg_left hlow.le hmu0
      linarith
    · have hsub3 : univ.filter (fun i => normMod b x i ^ 2 * (b : ℝ) < eps0 ^ 2)
          ⊆ univ.filter (fun i => ‖α i‖ < eps0 * r2) := by
        intro i hi
        have h1 := (Finset.mem_filter.1 hi).2
        rw [hsq] at h1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have h2 : ‖α i‖ ^ 2 * b < eps0 ^ 2 * N2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hN2pos] at h1; exact h1
        have h3 : ‖α i‖ ^ 2 < (eps0 * r2) ^ 2 := by
          have : eps0 ^ 2 * N2 ≤ eps0 ^ 2 * (b * r2 ^ 2) :=
            mul_le_mul_of_nonneg_left hup.le (sq_nonneg _)
          have h4 : ‖α i‖ ^ 2 * b < (eps0 * r2) ^ 2 * b := by nlinarith
          exact lt_of_mul_lt_mul_right h4 hbpos.le
        have h0 : 0 ≤ eps0 * r2 := mul_nonneg heps hr2.le
        exact lt_of_pow_lt_pow_left₀ 2 h0 h3
      have hc := Finset.card_le_card hsub3
      have : ((univ.filter (fun i => normMod b x i ^ 2 * (b : ℝ) < eps0 ^ 2)).card : ℝ) < K := by
        calc _ ≤ ((univ.filter (fun i => ‖α i‖ < eps0 * r2)).card : ℝ) := by exact_mod_cast hc
          _ < _ := n3'
          _ ≤ K := hK
      exact_mod_cast this.le
  have hm1 := count_small b (r := r1) hr1.le ht1
  have hm2 := max_tail b (s := r2) hr2.le
  have hm3 := count_small b (r := eps0 * r2) (mul_nonneg heps hr2.le) ht3
  refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _)
    (le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_))
  rw [← ofReal_measureReal, ← ofReal_measureReal, ← ofReal_measureReal]
  unfold delocBound
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hm1) (ENNReal.ofReal_le_ofReal hm2))
    (ENNReal.ofReal_le_ofReal hm3)

end Deloc

section HypF

variable (b : ℕ)

/-- **HypNorm**, the first two statements of (5.2): with probability at least `1 - δN` the
Gaussian matrix of Section 5.1 has `λ1 ≥ 1` and all eigenvalues in `[-4, 4]`. Xiao (Section 5.2)
derives this from Ramírez–Rider–Virág, Theorem 1.1 and Proposition 3.5 (the edge limit
`b^{2/3}(2 - λ1, 2 - λ2) ⇒ (Λ0, Λ1)`, and the same for `-A`), and again in Proposition B.1. -/
def HypNorm (hb : 2 ≤ b) (δN : ℝ) : Prop :=
  gueLaw b {A | ¬ NormEv hb A} ≤ ENNReal.ofReal δN

/-- **HypGap**, the third statement of (5.2): with probability at least `1 - δG`,
`λ1 - λ2 ≥ gap`. Xiao (Section 5.2): `gap = b^{-3/4}` with probability `1 - o(1)` from
Ramírez–Rider–Virág, Theorem 1.1 and Proposition 3.5 (`Λ0 < Λ1` a.s.); Proposition B.1 of
Appendix B: `gap = b^{-0.77}`. -/
def HypGap (hb : 2 ≤ b) (gap δG : ℝ) : Prop :=
  gueLaw b {A | ¬ GapEv hb gap A} ≤ ENNReal.ofReal δG

/-- **HypHaar**: the moduli of the coordinates of the top eigenvector have the law of the moduli
of `α / ‖α‖`, `α` a standard complex Gaussian vector (Xiao, Section 5.2: "the law of its top
eigenspace is unitarily invariant ... Thus the moduli of the coordinates of v have the law of
independent standard complex Gaussian moduli divided by their Euclidean norm"). The moduli are
a.e. a measurable function of the matrix (the top eigenvalue is a.s. simple), which is the first
part. -/
def HypHaar (hb : 2 ≤ b) : Prop :=
  AEMeasurable (topMod hb) (gueLaw b) ∧
  (gueLaw b).map (topMod hb) = (gaussMeasure (Fin b)).map (normMod b)

open Classical in
theorem measurableSet_delocM (L : ℕ) (mu eps0 : ℝ) (K : ℕ) :
    MeasurableSet {m : Fin b → ℝ | ¬ DelocM L mu eps0 K m} := by
  have h1 : MeasurableSet {m : Fin b → ℝ |
      ∀ J : Finset (Fin b), J.card ≤ 4 * L → ∑ i ∈ J, m i ^ 2 ≤ mu} := by
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter (fun J => ?_)
    by_cases hJ : J.card ≤ 4 * L
    · simp only [hJ, true_implies]
      exact measurableSet_le (Finset.measurable_sum _ (fun i _ =>
        (measurable_pi_apply i).pow_const 2)) measurable_const
    · simp only [hJ, false_implies, Set.setOf_true]
      exact MeasurableSet.univ
  have h2 : MeasurableSet {m : Fin b → ℝ |
      (univ.filter (fun i => m i ^ 2 * (b : ℝ) < eps0 ^ 2)).card ≤ K} := by
    have he : {m : Fin b → ℝ | (univ.filter (fun i => m i ^ 2 * (b : ℝ) < eps0 ^ 2)).card ≤ K}
        = {m | ∑ i, (if m i ^ 2 * (b : ℝ) < eps0 ^ 2 then (1 : ℝ) else 0) ≤ K} := by
      ext m
      simp only [Set.mem_setOf_eq]
      rw [← Nat.cast_le (α := ℝ), Finset.card_filter]
      push_cast
      rfl
    rw [he]
    refine measurableSet_le (Finset.measurable_sum _ (fun i _ => Measurable.ite ?_
      measurable_const measurable_const)) measurable_const
    exact measurableSet_lt (((measurable_pi_apply i).pow_const 2).mul_const _) measurable_const
  have h3 : MeasurableSet {m : Fin b → ℝ | DelocM L mu eps0 K m} := h1.inter h2
  exact h3.compl

/-- **HypGUE from HypNorm, HypGap and HypHaar.** The spectral event of (5.2)–(5.3) fails with
probability at most `δN + δG + δD`, where `δD` bounds the failure of (5.3) for `α/‖α‖`. -/
theorem hypGUE_of (hb : 2 ≤ b) {L : ℕ} {gap mu eps0 : ℝ} {K : ℕ} {δN δG δD : ℝ}
    (hN : HypNorm b hb δN) (hG : HypGap b hb gap δG) (hH : HypHaar b hb)
    (hD : gaussMeasure (Fin b) {x | ¬ DelocM L mu eps0 K (normMod b x)} ≤ ENNReal.ofReal δD)
    (hδN : 0 ≤ δN) (hδG : 0 ≤ δG) (hδD : 0 ≤ δD) :
    HypGUE b L gap mu eps0 K (δN + δG + δD) := by
  have hsub : {A : Matrix (Fin b) (Fin b) ℂ | ¬ SpecEv b L gap mu eps0 K A}
      ⊆ {A | ¬ NormEv hb A} ∪ {A | ¬ GapEv hb gap A}
        ∪ (topMod hb) ⁻¹' {m | ¬ DelocM L mu eps0 K m} := by
    intro A hA
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_preimage, not_or, not_not] at hnot
    exact hA (specEv_of_eig hb hnot.1.1 hnot.1.2 hnot.2)
  have h3 : gueLaw b ((topMod hb) ⁻¹' {m | ¬ DelocM L mu eps0 K m}) ≤ ENNReal.ofReal δD := by
    refine le_trans (Measure.le_map_apply hH.1 _) ?_
    rw [hH.2, Measure.map_apply (measurable_normMod b) (measurableSet_delocM b L mu eps0 K)]
    exact hD
  unfold HypGUE
  refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _)
    (le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_))
  rw [ENNReal.ofReal_add (add_nonneg hδN hδG) hδD, ENNReal.ofReal_add hδN hδG]
  exact add_le_add (add_le_add hN hG) h3

private theorem wm__gh_jkivilin_536f7510_49 : True := trivial

theorem delocBound_nonneg (r2 t1 t3 : ℝ) : 0 ≤ delocBound b r2 t1 t3 := by
  unfold delocBound; positivity

end HypF

section ChainF

/-- **Main theorem with the remaining hypotheses named (stage F).** For `q ∈ {2, 3}` and
`b ≥ 2`: assume HypNorm (`δN`), HypGap (`gap`, `δG`) and HypHaar for the Gaussian matrix of
Section 5.1, the numeric conditions of the delocalization estimate (`DelocNum`) and of
Theorem B on `G_b` (`GbNum`), and `δN + δG + delocBound + δF ≤ 1/2`. Then for every prime
`p ∤ q`, every charge and every refutation of the Tseitin CNF mod `q` on `G_b` of depth at most
`d ≥ 1` and size `S` in the system of Section 2.2:
`L < 100 (p + 1) ((p - 1) ⌈4 log(4S + 4)⌉)^d`. -/
theorem gb_chain_F (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (b : ℕ) (hb : 2 ≤ b) (L : ℕ)
    {gap mu eps0 β h0 t0 δN δG δF r1 r2 t1 t3 : ℝ} {K : ℕ}
    (hNorm : HypNorm b hb δN) (hGap : HypGap b hb gap δG) (hHaar : HypHaar b hb)
    (hDN : DelocNum b L mu eps0 K r1 r2 t1 t3) (hN : GbNum b q L gap mu eps0 K β h0 t0 δF)
    (hδN : 0 ≤ δN) (hδG : 0 ≤ δG) (hδ : δN + δG + delocBound b r2 t1 t3 + δF ≤ 1 / 2)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (chg : Fin b × Fin b → ZMod q) {Fr : Type}
    (R : SP363.Refutation p (SP362.tseitin (Gb b) q (SP362B.toO (lexOrient b)) chg) Fr)
    (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    L < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have hD := deloc_prob b (by omega) hDN
  have hG := hypGUE_of b hb hNorm hGap hHaar hD hδN hδG (delocBound_nonneg b r2 t1 t3)
  exact gb_chain q hq2 hq3 b hb L hG hN
    (add_nonneg (add_nonneg hδN hδG) (delocBound_nonneg b r2 t1 t3)) hδ p hpq chg R d hd hdepth

end ChainF


/-! ## F2. HypNorm: `‖A‖op ≤ 4` (net argument) and `λ1 ≥ 1` (three-vector test, unitary
invariance of the minor, chi-square tails) -/

section NormNet

open Metric
open scoped InnerProductSpace

section QfLaw

variable (b : ℕ)

theorem gueMat_add (ξ η : Noise b) : gueMat b (ξ + η) = gueMat b ξ + gueMat b η := by
  funext i j
  simp only [gueMat, Matrix.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  split_ifs <;> apply Complex.ext <;> simp <;> ring

theorem gueMat_smul (c : ℝ) (ξ : Noise b) : gueMat b (c • ξ) = (c : ℂ) • gueMat b ξ := by
  funext i j
  simp only [gueMat, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
  split_ifs <;> apply Complex.ext <;> simp <;> ring
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_50

private theorem wm__gh_jkivilin_536f7510_50 : True := trivial

theorem qf_add (A B : Matrix (Fin b) (Fin b) ℂ) (x : Fin b → ℂ) :
    qf (A + B) x = qf A x + qf B x := by
  unfold qf; rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

theorem qf_smul (c : ℝ) (A : Matrix (Fin b) (Fin b) ℂ) (x : Fin b → ℂ) :
    qf ((c : ℂ) • A) x = c * qf A x := by
  unfold qf; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- `ξ ↦ x* A(ξ) x` as a continuous linear functional of the noise. -/
def qfL (x : Fin b → ℂ) : StrongDual ℝ (Noise b) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => qf (gueMat b ξ) x
      map_add' := fun ξ η => by simp only [gueMat_add, qf_add]
      map_smul' := fun c ξ => by simp only [gueMat_smul, qf_smul, RingHom.id_apply, smul_eq_mul] }

theorem qfL_apply (x : Fin b → ℂ) (ξ : Noise b) : qfL b x ξ = qf (gueMat b ξ) x := rfl

/-- Variance of the linear functional `L` under the Gaussian measure of Section 5.1. -/
def gueVar (L : StrongDual ℝ (Noise b)) : ℝ :=
  ∑ i, (b : ℝ)⁻¹ * L (Pi.single i 1, 0) ^ 2 +
    ∑ p : UP b, (2 * b : ℝ)⁻¹ * (L (0, Pi.single p (1, 0)) ^ 2 + L (0, Pi.single p (0, 1)) ^ 2)

theorem gueVar_nonneg (L : StrongDual ℝ (Noise b)) : 0 ≤ gueVar b L := by
  unfold gueVar
  apply add_nonneg <;> apply Finset.sum_nonneg <;> intro i _ <;> positivity

theorem charFunDual_gue (L : StrongDual ℝ (Noise b)) :
    charFunDual (gueMeasure b) L = Complex.exp (-(gueVar b L / 2) : ℝ) := by
  unfold gueMeasure
  rw [charFunDual_prod, charFunDual_pi, charFunDual_pi]
  simp_rw [charFunDual_gauss2, charFunDual_real, charFun_gaussianReal]
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  unfold gueVar
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.single_apply, NNReal.coe_inv,
    NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_ofNat]
  push_cast
  simp only [mul_zero, zero_mul, zero_sub]
  rw [add_div, Finset.sum_div, Finset.sum_div, neg_add, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib]

def gueVarN (L : StrongDual ℝ (Noise b)) : ℝ≥0 := ⟨gueVar b L, gueVar_nonneg b L⟩

/-- **Every linear functional of the Gaussian matrix is a centred Gaussian.** -/
theorem gue_linear_law (L : StrongDual ℝ (Noise b)) :
    (gueMeasure b).map L = gaussianReal 0 (gueVarN b L) := by
  have : IsProbabilityMeasure ((gueMeasure b).map L) := by infer_instance
  apply Measure.ext_of_charFunDual
  funext M
  rw [charFunDual_map, charFunDual_gue, charFunDual_real, charFun_gaussianReal]
  congr 1
  have hlin : ∀ y : ℝ, M y = y * M 1 := by
    intro y; rw [show y = y • (1 : ℝ) by simp, map_smul, smul_eq_mul, smul_eq_mul, mul_one]
  have hv : gueVar b (M.comp L) = gueVar b L * M 1 ^ 2 := by
    unfold gueVar
    simp only [ContinuousLinearMap.comp_apply, hlin (L _)]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl (fun i _ => ?_) <;> ring
  have hcoe : ((gueVarN b L : ℝ≥0) : ℝ) = gueVar b L := rfl
  rw [hv, hcoe]
  push_cast
  ring


theorem qf_single (i j : Fin b) (c : ℂ) (x : Fin b → ℂ) :
    qf (Matrix.single i j c) x = ((starRingEnd ℂ) (x i) * c * x j).re := by
  unfold qf
  rw [Matrix.single_mulVec_eq, dotProduct_smul, dotProduct_single, smul_eq_mul]
  congr 1
  simp only [Pi.star_apply, RCLike.star_def, mul_one]
  ring

theorem gueMat_diag (i : Fin b) :
    gueMat b (Pi.single i 1, 0) = Matrix.single i i (1 : ℂ) := by
  funext i' j'
  simp only [gueMat, Matrix.single_apply, Pi.zero_apply, Prod.fst_zero]
  by_cases h1 : i' < j'
  · rw [dif_pos h1, if_neg]
    · apply Complex.ext <;> simp
    · rintro ⟨rfl, rfl⟩; exact lt_irrefl _ h1
  · by_cases h2 : j' < i'
    · rw [dif_neg h1, dif_pos h2, if_neg]
      · apply Complex.ext <;> simp
      · rintro ⟨rfl, rfl⟩; exact lt_irrefl _ h2
    · have : i' = j' := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      subst this
      rw [dif_neg h1, dif_neg h2]
      by_cases e : i = i'
      · subst e; simp
      · rw [if_neg (fun h => e h.1), Pi.single_apply, if_neg (Ne.symm e)]; simp

theorem single_UP (p : UP b) (v : ℝ × ℝ) {i j : Fin b} (h : i < j) :
    Pi.single (M := fun _ : UP b => ℝ × ℝ) p v ⟨(i, j), h⟩ = if i = p.1.1 ∧ j = p.1.2 then v else 0 := by
  rw [Pi.single_apply]
  congr 1
  apply propext
  rw [Subtype.ext_iff, Prod.ext_iff]

theorem gueMat_re (p : UP b) :
    gueMat b (0, Pi.single p (1, 0)) = Matrix.single p.1.1 p.1.2 (1 : ℂ) +
      Matrix.single p.1.2 p.1.1 (1 : ℂ) := by
  obtain ⟨⟨a, c⟩, hac⟩ := p
  have hac' : a < c := hac
  funext i' j'
  simp only [gueMat, Matrix.add_apply, Matrix.single_apply, Pi.zero_apply]
  by_cases h1 : i' < j'
  · rw [dif_pos h1, single_UP]
    by_cases e : i' = a ∧ j' = c
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_neg]
      · apply Complex.ext <;> simp
      · rintro ⟨rfl, -⟩; exact lt_irrefl _ hac'
    · rw [if_neg e, if_neg (fun h => e ⟨h.1.symm, h.2.symm⟩), if_neg]
      · apply Complex.ext <;> simp
      · rintro ⟨rfl, rfl⟩; exact lt_asymm h1 hac'
  · by_cases h2 : j' < i'
    · rw [dif_neg h1, dif_pos h2, single_UP]
      by_cases e : j' = a ∧ i' = c
      · obtain ⟨rfl, rfl⟩ := e
        rw [if_pos ⟨rfl, rfl⟩, if_neg, if_pos ⟨rfl, rfl⟩]
        · apply Complex.ext <;> simp
        · rintro ⟨rfl, -⟩; exact lt_irrefl _ hac'
      · rw [if_neg e, if_neg, if_neg (fun h => e ⟨h.2.symm, h.1.symm⟩)]
        · apply Complex.ext <;> simp
        · rintro ⟨rfl, rfl⟩; exact lt_asymm h2 hac'
    · rw [dif_neg h1, dif_neg h2, if_neg, if_neg]
      · simp
      · rintro ⟨rfl, rfl⟩; exact h2 hac'
      · rintro ⟨rfl, rfl⟩; exact h1 hac'

theorem gueMat_im (p : UP b) :
    gueMat b (0, Pi.single p (0, 1)) = Matrix.single p.1.1 p.1.2 Complex.I +
      Matrix.single p.1.2 p.1.1 (-Complex.I) := by
  obtain ⟨⟨a, c⟩, hac⟩ := p
  have hac' : a < c := hac
  funext i' j'
  simp only [gueMat, Matrix.add_apply, Matrix.single_apply, Pi.zero_apply]
  by_cases h1 : i' < j'
  · rw [dif_pos h1, single_UP]
    by_cases e : i' = a ∧ j' = c
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_neg]
      · apply Complex.ext <;> simp
      · rintro ⟨rfl, -⟩; exact lt_irrefl _ hac'
    · rw [if_neg e, if_neg (fun h => e ⟨h.1.symm, h.2.symm⟩), if_neg]
      · apply Complex.ext <;> simp
      · rintro ⟨rfl, rfl⟩; exact lt_asymm h1 hac'
  · by_cases h2 : j' < i'
    · rw [dif_neg h1, dif_pos h2, single_UP]
      by_cases e : j' = a ∧ i' = c
      · obtain ⟨rfl, rfl⟩ := e
        rw [if_pos ⟨rfl, rfl⟩, if_neg, if_pos ⟨rfl, rfl⟩]
        · apply Complex.ext <;> simp
        · rintro ⟨rfl, -⟩; exact lt_irrefl _ hac'
      · rw [if_neg e, if_neg, if_neg (fun h => e ⟨h.2.symm, h.1.symm⟩)]
        · apply Complex.ext <;> simp
        · rintro ⟨rfl, rfl⟩; exact lt_asymm h2 hac'
    · rw [dif_neg h1, dif_neg h2, if_neg, if_neg]
      · simp
      · rintro ⟨rfl, rfl⟩; exact h2 hac'
      · rintro ⟨rfl, rfl⟩; exact h1 hac'
theorem sq_sum_UP (a : Fin b → ℝ) :
    (∑ i, a i) ^ 2 = ∑ i, a i ^ 2 + 2 * ∑ p : UP b, a p.1.1 * a p.1.2 := by
  classical
  have hsub : ∑ p : UP b, a p.1.1 * a p.1.2
      = ∑ q ∈ univ.filter (fun q : Fin b × Fin b => q.1 < q.2), a q.1 * a q.2 := by
    rw [Finset.sum_subtype (univ.filter (fun q : Fin b × Fin b => q.1 < q.2))
      (p := fun q : Fin b × Fin b => q.1 < q.2) (fun q => by simp) (fun q => a q.1 * a q.2)]
  have hswap : ∑ q ∈ univ.filter (fun q : Fin b × Fin b => q.2 < q.1), a q.1 * a q.2
      = ∑ q ∈ univ.filter (fun q : Fin b × Fin b => q.1 < q.2), a q.1 * a q.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap (by simp) (by simp) (by simp) (by simp) ?_
    intro q _; simp [mul_comm]
  have hdiag : ∑ q ∈ univ.filter (fun q : Fin b × Fin b => ¬ q.1 < q.2 ∧ ¬ q.2 < q.1),
      a q.1 * a q.2 = ∑ i, a i ^ 2 := by
    have : univ.filter (fun q : Fin b × Fin b => ¬ q.1 < q.2 ∧ ¬ q.2 < q.1)
        = univ.image (fun i => (i, i)) := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, not_lt]
      constructor
      · intro h; exact ⟨i, rfl, le_antisymm h.2 h.1⟩
      · rintro ⟨k, rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
    rw [this, Finset.sum_image (by intro x _ y _ h; simpa using h)]
    simp [sq]
  have htot : (∑ i, a i) ^ 2 = ∑ q : Fin b × Fin b, a q.1 * a q.2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    rfl
  rw [htot, hsub, ← Finset.sum_filter_add_sum_filter_not univ (fun q : Fin b × Fin b => q.1 < q.2)]
  rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun q : Fin b × Fin b => ¬ q.1 < q.2)
    (fun q : Fin b × Fin b => q.2 < q.1), Finset.filter_filter, Finset.filter_filter]
  have e1 : univ.filter (fun q : Fin b × Fin b => ¬ q.1 < q.2 ∧ q.2 < q.1)
      = univ.filter (fun q : Fin b × Fin b => q.2 < q.1) := by
    ext q; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨not_lt.2 h.le, h⟩
  rw [e1, hswap, hdiag]
  ring

/-- **Law of a quadratic form**: `x* A x` is `N(0, ‖x‖⁴ / b)` under the Gaussian matrix. -/
theorem gueVar_qfL (x : Fin b → ℂ) : gueVar b (qfL b x) = nsq x ^ 2 / b := by
  unfold gueVar
  simp only [qfL_apply, gueMat_diag, gueMat_re, gueMat_im, qf_add, qf_single]
  have h1 : ∀ i, ((starRingEnd ℂ) (x i) * 1 * x i).re = ‖x i‖ ^ 2 := by
    intro i
    rw [mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have h2 : ∀ p : UP b,
      (((starRingEnd ℂ) (x p.1.1) * 1 * x p.1.2).re + ((starRingEnd ℂ) (x p.1.2) * 1 * x p.1.1).re)
          ^ 2 +
        (((starRingEnd ℂ) (x p.1.1) * Complex.I * x p.1.2).re
          + ((starRingEnd ℂ) (x p.1.2) * -Complex.I * x p.1.1).re) ^ 2
        = 4 * (‖x p.1.1‖ ^ 2 * ‖x p.1.2‖ ^ 2) := by
    intro p
    set u := x p.1.1
    set v := x p.1.2
    have hu := Complex.sq_norm u
    have hv := Complex.sq_norm v
    rw [Complex.normSq_apply] at hu hv
    rw [hu, hv]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  simp only [h1, h2]
  unfold nsq
  rw [sq_sum_UP b (fun i => ‖x i‖ ^ 2), add_div, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl (fun i _ => ?_) <;> ring

end QfLaw


section NormBound

variable {b : ℕ}

theorem gauss_right_tail {v : ℝ≥0} (hv : 0 < (v : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {y | t ≤ y} ≤ Real.exp (-(t ^ 2 / (2 * v))) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) t
    (div_nonneg ht hv.le : 0 ≤ t / v) (integrable_exp_mul_gaussianReal (t / v))
  rw [mgf_gaussianReal HasLaw.id, ← Real.exp_add] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

theorem gauss_abs_tail {v : ℝ≥0} (hv : 0 < (v : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {y | t ≤ |y|} ≤ 2 * Real.exp (-(t ^ 2 / (2 * v))) := by
  have hsub : {y : ℝ | t ≤ |y|} ⊆ {y | t ≤ y} ∪ (fun y => -y) ⁻¹' {y | t ≤ y} := by
    intro y hy
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_51
    simp only [Set.mem_setOf_eq] at hy
    rcases le_abs'.1 hy with h | h
    · right; simp only [Set.mem_preimage, Set.mem_setOf_eq]; linarith
    · left; exact h
  have hneg : (gaussianReal 0 v).real ((fun y => -y) ⁻¹' {y | t ≤ y})
      = (gaussianReal 0 v).real {y | t ≤ y} := by
    rw [← map_measureReal_apply (by fun_prop : Measurable fun y : ℝ => -y)
      (show MeasurableSet {y : ℝ | t ≤ y} from measurableSet_Ici), gaussianReal_map_neg, neg_zero]
  calc (gaussianReal 0 v).real {y | t ≤ |y|}
      ≤ (gaussianReal 0 v).real ({y | t ≤ y} ∪ (fun y => -y) ⁻¹' {y | t ≤ y}) :=
        measureReal_mono hsub
    _ ≤ (gaussianReal 0 v).real {y | t ≤ y}
        + (gaussianReal 0 v).real ((fun y => -y) ⁻¹' {y | t ≤ y}) := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(t ^ 2 / (2 * v))) := by
        rw [hneg]; linarith [gauss_right_tail hv ht]

/-- **Tail of a quadratic form of the Gaussian matrix** at a unit vector. -/
theorem qf_tail (hb : 1 ≤ b) {x : Fin b → ℂ} (hx : nsq x = 1) {t : ℝ} (ht : 0 ≤ t) :
    (gueMeasure b).real {ξ | t ≤ |qf (gueMat b ξ) x|} ≤ 2 * Real.exp (-(t ^ 2 * b / 2)) := by
  have hpre : {ξ | t ≤ |qf (gueMat b ξ) x|} = (qfL b x) ⁻¹' {y | t ≤ |y|} := rfl
  have hv : ((gueVarN b (qfL b x) : ℝ≥0) : ℝ) = 1 / b := by
    show gueVar b (qfL b x) = 1 / b
    rw [gueVar_qfL, hx]; ring
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [hpre, ← map_measureReal_apply (qfL b x).continuous.measurable
    (measurableSet_le measurable_const continuous_abs.measurable), gue_linear_law]
  refine (gauss_abs_tail (by rw [hv]; positivity) ht).trans (le_of_eq ?_)
  rw [hv]
  congr 2
  field_simp


private theorem wm__gh_jkivilin_536f7510_51 : True := trivial

theorem finrank_E (b : ℕ) : Module.finrank ℝ (EuclideanSpace ℂ (Fin b)) = 2 * b := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace,
    Fintype.card_fin]

/-- **Volume bound for separated sets on the unit sphere of `ℂ^b`.** -/
theorem sep_card_le (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) (F : Finset (EuclideanSpace ℂ (Fin b)))
    (hF : ∀ x ∈ F, ‖x‖ = 1) (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ε ≤ ‖x - y‖) :
    (F.card : ℝ) ≤ (1 + 2 / ε) ^ (2 * b) := by
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  set μ : Measure (EuclideanSpace ℂ (Fin b)) := Measure.addHaar with hμ
  set d := Module.finrank ℝ (EuclideanSpace ℂ (Fin b)) with hd
  have hd2 : d = 2 * b := finrank_E b
  have hdisj : (F : Set (EuclideanSpace ℂ (Fin b))).PairwiseDisjoint (fun c => ball c (ε / 2)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := hsep x hx y hy hxy
    linarith
  have hsub : (⋃ c ∈ F, ball c (ε / 2)) ⊆ ball (0 : EuclideanSpace ℂ (Fin b)) (1 + ε / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨c, hc, hzc⟩ := hz
    rw [mem_ball, dist_eq_norm] at hzc
    rw [mem_ball, dist_zero_right]
    have h1 := norm_le_insert' z c
    have h2 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
      have := norm_add_le c (z - c); simp at this; linarith [norm_sub_rev z c]
    rw [hF c hc] at h2
    linarith
  have hunion : μ (⋃ c ∈ F, ball c (ε / 2)) = F.card * (ENNReal.ofReal ((ε / 2) ^ d) * μ (ball 0 1))
      := by
    rw [measure_biUnion_finset hdisj (fun c _ => measurableSet_ball)]
    rw [Finset.sum_congr rfl (fun c _ => Measure.addHaar_ball μ c (by positivity : 0 ≤ ε / 2))]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hle := measure_mono (μ := μ) hsub
  rw [hunion, Measure.addHaar_ball μ 0 (by positivity : 0 ≤ 1 + ε / 2)] at hle
  have hV0 : μ (ball (0 : EuclideanSpace ℂ (Fin b)) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hVt : μ (ball (0 : EuclideanSpace ℂ (Fin b)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hle
  have hle2 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle2
  have hle3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle2
  have hpos : 0 < (ε / 2) ^ d := by positivity
  have : (1 + 2 / ε) ^ d = (1 + ε / 2) ^ d / (ε / 2) ^ d := by
    rw [← div_pow]; congr 1; field_simp; ring
  rw [← hd2, this, le_div_iff₀ hpos]
  exact hle3

/-- **An `ε`-net of the unit sphere of `ℂ^b`** with at most `(1 + 2/ε)^{2b}` points. -/
theorem exists_net (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (EuclideanSpace ℂ (Fin b)), (∀ y ∈ C, ‖y‖ = 1) ∧
      (C.card : ℝ) ≤ (1 + 2 / ε) ^ (2 * b) ∧
      ∀ x : EuclideanSpace ℂ (Fin b), ‖x‖ = 1 → ∃ y ∈ C, ‖x - y‖ < ε := by
  classical
  set K := ⌊(1 + 2 / ε) ^ (2 * b)⌋₊ with hK
  let P : ℕ → Prop := fun n => ∃ F : Finset (EuclideanSpace ℂ (Fin b)), (∀ x ∈ F, ‖x‖ = 1) ∧
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ε ≤ ‖x - y‖) ∧ F.card = n
  have hbound : ∀ n, P n → n ≤ K := by
    rintro n ⟨F, hF1, hF2, rfl⟩
    exact Nat.le_floor (sep_card_le hb hε F hF1 hF2)
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  have hspec : P (Nat.findGreatest P K) := Nat.findGreatest_spec (Nat.zero_le K) hP0
  obtain ⟨F, hF1, hF2, hFc⟩ := hspec
  refine ⟨F, hF1, ?_, ?_⟩
  · exact sep_card_le hb hε F hF1 hF2
  · intro x hx
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    have hxF : x ∉ F := by
      intro hxF
      have := hno x hxF
      simp at this
      linarith
    have hP : P (Nat.findGreatest P K + 1) := by
      refine ⟨insert x F, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hx
        · exact hF1 y hy
      · intro y hy z hz hyz
        rcases Finset.mem_insert.1 hy with rfl | hy' <;>
          rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact absurd rfl hyz
        · exact hno z hz'
        · rw [norm_sub_rev]; exact hno y hy'
        · exact hF2 y hy' z hz' hyz
      · rw [Finset.card_insert_of_notMem hxF, hFc]
    have h1 := hbound _ hP
    have h2 := Nat.le_findGreatest h1 hP
    omega


/-- **Net bound for a Hermitian matrix.** If `|y* A y| < t` on an `ε`-net of the unit sphere,
then every eigenvalue has modulus `< t / (1 - 2ε²)`. -/
theorem eig_bound_of_net {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian) {ε t : ℝ}
    (hε : 0 < ε) (hε2 : 2 * ε ^ 2 < 1) (C : Finset (EuclideanSpace ℂ (Fin b)))
    (hC : ∀ x : EuclideanSpace ℂ (Fin b), ‖x‖ = 1 → ∃ y ∈ C, ‖x - y‖ < ε)
    (hC1 : ∀ y ∈ C, ‖y‖ = 1) (hq : ∀ y ∈ C, |qf A (WithLp.ofLp y)| < t) (j : Fin b) :
    |hA.eigenvalues j| * (1 - 2 * ε ^ 2) < t := by
  classical
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image univ (fun k => |hA.eigenvalues k|)
    ⟨j, mem_univ j⟩
  set Λ := |hA.eigenvalues j0| with hΛ
  set u := hA.eigenvectorBasis j0 with hu
  have hu1 : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j0
  obtain ⟨y, hyC, hyu⟩ := hC u hu1
  have hy1 := hC1 y hyC
  set c : Fin b → ℝ := fun k => ‖star ⇑(hA.eigenvectorBasis k) ⬝ᵥ WithLp.ofLp y‖ ^ 2 with hc
  have hsum : ∑ k, c k = 1 := by
    rw [hc, eig_parseval hA]
    unfold nsq
    rw [← EuclideanSpace.norm_sq_eq, hy1]; norm_num
  have hcnn : ∀ k, 0 ≤ c k := fun k => by positivity
  have hqf : qf A (WithLp.ofLp y) = ∑ k, hA.eigenvalues k * c k := qf_eigen hA _
  have hinner : star ⇑u ⬝ᵥ WithLp.ofLp y = ⟪u, y⟫_ℂ := (eig_coord hA _ j0).symm
  have hre : (⟪u, y⟫_ℂ).re = 1 - ‖u - y‖ ^ 2 / 2 := by
    have h := @norm_sub_sq ℂ _ _ _ _ u y
    rw [hu1, hy1] at h
    have : RCLike.re ⟪u, y⟫_ℂ = (⟪u, y⟫_ℂ).re := rfl
    rw [this] at h
    linarith
  have hc0 : (1 - ε ^ 2 / 2) ^ 2 ≤ c j0 := by
    have h1 : (⟪u, y⟫_ℂ).re ^ 2 ≤ ‖⟪u, y⟫_ℂ‖ ^ 2 := by
      have := Complex.abs_re_le_norm (⟪u, y⟫_ℂ)
      have h0 : 0 ≤ |(⟪u, y⟫_ℂ).re| := abs_nonneg _
      calc (⟪u, y⟫_ℂ).re ^ 2 = |(⟪u, y⟫_ℂ).re| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ h0 this 2
    have h2 : 1 - ε ^ 2 / 2 ≤ (⟪u, y⟫_ℂ).re := by
      rw [hre]
      have : ‖u - y‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyu.le 2
      linarith
    have h3 : 0 ≤ 1 - ε ^ 2 / 2 := by nlinarith
    have : c j0 = ‖⟪u, y⟫_ℂ‖ ^ 2 := by rw [hc]; simp only; rw [hinner]
    rw [this]
    calc (1 - ε ^ 2 / 2) ^ 2 ≤ (⟪u, y⟫_ℂ).re ^ 2 := pow_le_pow_left₀ h3 h2 2
      _ ≤ _ := h1
  have hrest : |∑ k ∈ univ.erase j0, hA.eigenvalues k * c k| ≤ Λ * (1 - c j0) := by
    have hs : ∑ k ∈ univ.erase j0, c k = 1 - c j0 := by
      rw [← hsum, ← Finset.add_sum_erase univ c (mem_univ j0)]; ring
    calc |∑ k ∈ univ.erase j0, hA.eigenvalues k * c k|
        ≤ ∑ k ∈ univ.erase j0, |hA.eigenvalues k * c k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ univ.erase j0, Λ * c k := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (hcnn k)]
          exact mul_le_mul_of_nonneg_right (hj0 k (mem_univ k)) (hcnn k)
      _ = Λ * (1 - c j0) := by rw [← Finset.mul_sum, hs]
  have hsplit : qf A (WithLp.ofLp y)
      = hA.eigenvalues j0 * c j0 + ∑ k ∈ univ.erase j0, hA.eigenvalues k * c k := by
    rw [hqf, ← Finset.add_sum_erase univ _ (mem_univ j0)]
  have hlow : Λ * (2 * c j0 - 1) ≤ |qf A (WithLp.ofLp y)| := by
    rw [hsplit]
    have h1 : |hA.eigenvalues j0 * c j0| = Λ * c j0 := by
      rw [abs_mul, abs_of_nonneg (hcnn j0)]
    have := abs_sub_abs_le_abs_sub (hA.eigenvalues j0 * c j0)
      (-(∑ k ∈ univ.erase j0, hA.eigenvalues k * c k))
    rw [sub_neg_eq_add, abs_neg, h1] at this
    linarith
  have hkey : 1 - 2 * ε ^ 2 ≤ 2 * c j0 - 1 := by nlinarith
  have hΛ0 : 0 ≤ Λ := abs_nonneg _
  calc |hA.eigenvalues j| * (1 - 2 * ε ^ 2) ≤ Λ * (1 - 2 * ε ^ 2) :=
        mul_le_mul_of_nonneg_right (hj0 j (mem_univ j)) (by linarith)
    _ ≤ Λ * (2 * c j0 - 1) := mul_le_mul_of_nonneg_left hkey hΛ0
    _ ≤ |qf A (WithLp.ofLp y)| := hlow
    _ < t := hq y hyC

end NormBound

section NormProb

variable (b : ℕ)

/-- `‖A‖op ≤ 4`: every eigenvalue in `[-4, 4]`. -/
def BndEv (A : Matrix (Fin b) (Fin b) ℂ) : Prop :=
  ∃ hA : A.IsHermitian, ∀ i, |hA.eigenvalues i| ≤ 4

/-- `λ1 ≥ 1`. -/
def TopEv (hb : 2 ≤ b) (A : Matrix (Fin b) (Fin b) ℂ) : Prop :=
  ∃ hA : A.IsHermitian, 1 ≤ hA.eigenvalues₀ (kTop hb)

/-- Failure probability of `‖A‖op ≤ 4` from the `1/5`-net: `2 · 121^b · exp(-(92/25)² b / 2)`. -/
def normFail : ℝ := 2 * 121 ^ b * Real.exp (-((92 / 25) ^ 2 * b / 2))

theorem measurable_qf_mat (y : Fin b → ℂ) :
    Measurable (fun A : Matrix (Fin b) (Fin b) ℂ => qf A y) := by
  unfold qf dotProduct mulVec
  fun_prop

theorem measurableSet_herm : MeasurableSet {A : Matrix (Fin b) (Fin b) ℂ | A.IsHermitian} := by
  have h : {A : Matrix (Fin b) (Fin b) ℂ | A.IsHermitian}
      = ⋂ i, ⋂ j, {A | star (A j i) = A i j} := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Matrix.IsHermitian.ext_iff]
  rw [h]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))
  have h1 : Measurable (fun A : Matrix (Fin b) (Fin b) ℂ => A j i) := by fun_prop
  have h2 : Measurable (fun A : Matrix (Fin b) (Fin b) ℂ => A i j) := by fun_prop
  exact measurableSet_eq_fun (Complex.continuous_conj.measurable.comp h1) h2

/-- **`‖A‖op ≤ 4` with probability at least `1 - normFail b`** for the Gaussian matrix of
Section 5.1 (`ε`-net with `ε = 1/5` and the Gaussian tail of `y* A y`). -/
theorem bnd_prob (hb : 1 ≤ b) :
    gueLaw b {A | ¬ BndEv b A} ≤ ENNReal.ofReal (normFail b) := by
  classical
  obtain ⟨C, hC1, hCc, hC⟩ := exists_net hb (by norm_num : (0 : ℝ) < 1 / 5)
  set t : ℝ := 92 / 25 with ht
  set T : Set (Matrix (Fin b) (Fin b) ℂ) :=
    {A | ¬ A.IsHermitian} ∪ ⋃ y ∈ C, {A | t ≤ |qf A (WithLp.ofLp y)|} with hT
  have hsub : {A | ¬ BndEv b A} ⊆ T := by
    intro A hA
    by_contra hnot
    simp only [hT, Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion, not_or, not_exists,
      not_le, not_not] at hnot
    obtain ⟨hH, hq⟩ := hnot
    apply hA
    refine ⟨hH, fun j => ?_⟩
    have := eig_bound_of_net hH (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num) C hC hC1
      (fun y hy => hq y hy) j
    nlinarith [abs_nonneg (hH.eigenvalues j)]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_52
  have hTm : MeasurableSet T := by
    refine (measurableSet_herm b).compl.union ?_
    refine Finset.measurableSet_biUnion C (fun y _ => ?_)
    exact measurableSet_le measurable_const (measurable_qf_mat b _).abs
  have hpre : gueMat b ⁻¹' T = ⋃ y ∈ C, {ξ | t ≤ |qf (gueMat b ξ) (WithLp.ofLp y)|} := by
    ext ξ
    simp only [hT, Set.mem_preimage, Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion,
      gueMat_herm b ξ, not_true_eq_false, false_or]
  have hone : ∀ y ∈ C, (gueMeasure b) {ξ | t ≤ |qf (gueMat b ξ) (WithLp.ofLp y)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 * b / 2))) := by
    intro y hy
    have hn : nsq (WithLp.ofLp y) = 1 := by
      unfold nsq; rw [← EuclideanSpace.norm_sq_eq, hC1 y hy]; norm_num
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (qf_tail hb hn (by norm_num))
  calc gueLaw b {A | ¬ BndEv b A} ≤ gueLaw b T := measure_mono hsub
    _ = gueMeasure b (gueMat b ⁻¹' T) := Measure.map_apply (measurable_gueMat b) hTm
    _ ≤ ∑ y ∈ C, gueMeasure b {ξ | t ≤ |qf (gueMat b ξ) (WithLp.ofLp y)|} := by
        rw [hpre]; exact measure_biUnion_finset_le _ _
    _ ≤ ∑ y ∈ C, ENNReal.ofReal (2 * Real.exp (-(t ^ 2 * b / 2))) := Finset.sum_le_sum hone
    _ = ENNReal.ofReal (C.card * (2 * Real.exp (-(t ^ 2 * b / 2)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (normFail b) := by
        apply ENNReal.ofReal_le_ofReal
        unfold normFail
        have h11 : ((1 : ℝ) + 2 / (1 / 5)) ^ (2 * b) = 121 ^ b := by
          rw [pow_mul]; norm_num
        rw [h11] at hCc
        have he : 0 ≤ 2 * Real.exp (-(t ^ 2 * b / 2)) := by positivity
        calc (C.card : ℝ) * (2 * Real.exp (-(t ^ 2 * b / 2)))
            ≤ 121 ^ b * (2 * Real.exp (-(t ^ 2 * b / 2))) := mul_le_mul_of_nonneg_right hCc he
          _ = _ := by rw [ht]; ring

/-- **HypTop**, the part of HypNorm not covered by `bnd_prob`: with probability at least `1 - δT`
the Gaussian matrix of Section 5.1 has `λ1 ≥ 1` (Xiao, (5.2)). Proved as `hypTop_holds`. -/
def HypTop (hb : 2 ≤ b) (δT : ℝ) : Prop :=
  gueLaw b {A | ¬ TopEv b hb A} ≤ ENNReal.ofReal δT

/-- **HypNorm reduced to HypTop**: the operator-norm half of HypNorm is proved. -/
theorem hypNorm_of_top (hb : 2 ≤ b) {δT : ℝ} (hT : HypTop b hb δT) (hδT : 0 ≤ δT) :
    HypNorm b hb (δT + normFail b) := by
  have hsub : {A : Matrix (Fin b) (Fin b) ℂ | ¬ NormEv hb A}
      ⊆ {A | ¬ TopEv b hb A} ∪ {A | ¬ BndEv b A} := by
    intro A hA
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hnot
    obtain ⟨⟨hA1, h1⟩, ⟨hA2, h4⟩⟩ := hnot
    exact hA ⟨hA1, h1, h4⟩
  have hnf : 0 ≤ normFail b := by unfold normFail; positivity
  unfold HypNorm
  calc gueLaw b {A | ¬ NormEv hb A}
      ≤ gueLaw b ({A | ¬ TopEv b hb A} ∪ {A | ¬ BndEv b A}) := measure_mono hsub
    _ ≤ gueLaw b {A | ¬ TopEv b hb A} + gueLaw b {A | ¬ BndEv b A} := measure_union_le _ _
    _ ≤ ENNReal.ofReal δT + ENNReal.ofReal (normFail b) := add_le_add hT (bnd_prob b (by omega))
    _ = ENNReal.ofReal (δT + normFail b) := (ENNReal.ofReal_add hδT hnf).symm

end NormProb

end NormNet

section GUEInvariance


section GUEV

variable (n : ℕ)

/-- The Gaussian Hermitian matrix of size `n` with diagonal variance `s` (off-diagonal real and
imaginary parts of variance `s / 2`). -/
def gueMeasureV (s : ℝ≥0) : Measure (Noise n) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 s).prod
    (Measure.pi fun _ : UP n => (gaussianReal 0 (s / 2)).prod (gaussianReal 0 (s / 2)))

private theorem wm__gh_jkivilin_536f7510_52 : True := trivial

instance (s : ℝ≥0) : IsProbabilityMeasure (gueMeasureV n s) := by
  unfold gueMeasureV; infer_instance

theorem gueMeasure_eq (b : ℕ) : gueMeasure b = gueMeasureV b (b : ℝ≥0)⁻¹ := by
  unfold gueMeasure gueMeasureV
  rw [show (2 * b : ℝ≥0)⁻¹ = (b : ℝ≥0)⁻¹ / 2 by rw [mul_inv, div_eq_mul_inv, mul_comm]]

def gueVarV (s : ℝ≥0) (L : StrongDual ℝ (Noise n)) : ℝ :=
  ∑ i, (s : ℝ) * L (Pi.single i 1, 0) ^ 2 +
    ∑ p : UP n, ((s : ℝ) / 2) * (L (0, Pi.single p (1, 0)) ^ 2 + L (0, Pi.single p (0, 1)) ^ 2)

theorem gueVarV_nonneg (s : ℝ≥0) (L : StrongDual ℝ (Noise n)) : 0 ≤ gueVarV n s L := by
  unfold gueVarV
  apply add_nonneg <;> apply Finset.sum_nonneg <;> intro i _ <;> positivity

theorem charFunDual_gueV (s : ℝ≥0) (L : StrongDual ℝ (Noise n)) :
    charFunDual (gueMeasureV n s) L = Complex.exp (-(gueVarV n s L / 2) : ℝ) := by
  unfold gueMeasureV
  rw [charFunDual_prod, charFunDual_pi, charFunDual_pi]
  simp_rw [charFunDual_gauss2, charFunDual_real, charFun_gaussianReal]
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  unfold gueVarV
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.single_apply, NNReal.coe_div,
    NNReal.coe_ofNat]
  push_cast
  simp only [mul_zero, zero_mul, zero_sub]
  rw [add_div, Finset.sum_div, Finset.sum_div, neg_add, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib]

def gueVarVN (s : ℝ≥0) (L : StrongDual ℝ (Noise n)) : ℝ≥0 := ⟨gueVarV n s L, gueVarV_nonneg n s L⟩

theorem gue_linear_lawV (s : ℝ≥0) (L : StrongDual ℝ (Noise n)) :
    (gueMeasureV n s).map L = gaussianReal 0 (gueVarVN n s L) := by
  have : IsProbabilityMeasure ((gueMeasureV n s).map L) := by infer_instance
  apply Measure.ext_of_charFunDual
  funext M
  rw [charFunDual_map, charFunDual_gueV, charFunDual_real, charFun_gaussianReal]
  congr 1
  have hlin : ∀ y : ℝ, M y = y * M 1 := by
    intro y; rw [show y = y • (1 : ℝ) by simp, map_smul, smul_eq_mul, smul_eq_mul, mul_one]
  have hv : gueVarV n s (M.comp L) = gueVarV n s L * M 1 ^ 2 := by
    unfold gueVarV
    simp only [ContinuousLinearMap.comp_apply, hlin (L _)]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl (fun i _ => ?_) <;> ring
  have hcoe : ((gueVarVN n s L : ℝ≥0) : ℝ) = gueVarV n s L := rfl
  rw [hv, hcoe]
  push_cast
  ring

/-- Every linear functional of the noise is a combination of the coordinates. -/
theorem noise_expand (L : StrongDual ℝ (Noise n)) (ξ : Noise n) :
    L ξ = ∑ i, ξ.1 i * L (Pi.single i 1, 0) +
      ∑ p : UP n, ((ξ.2 p).1 * L (0, Pi.single p (1, 0)) + (ξ.2 p).2 * L (0, Pi.single p (0, 1))) := by
  have h1 : ξ = ∑ i, ξ.1 i • ((Pi.single i 1, 0) : Noise n) +
      ∑ p : UP n, ((ξ.2 p).1 • ((0, Pi.single p (1, 0)) : Noise n)
        + (ξ.2 p).2 • ((0, Pi.single p (0, 1)) : Noise n)) := by
    ext i
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Prod.fst_sum, apply_ite Prod.fst]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, apply_ite Prod.snd]
  conv_lhs => rw [h1]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

theorem dual_ext {L M : StrongDual ℝ (Noise n)}
    (hd : ∀ i, L (Pi.single i 1, 0) = M (Pi.single i 1, 0))
    (h1 : ∀ p, L (0, Pi.single p (1, 0)) = M (0, Pi.single p (1, 0)))
    (h2 : ∀ p, L (0, Pi.single p (0, 1)) = M (0, Pi.single p (0, 1))) : L = M := by
  refine ContinuousLinearMap.ext (fun ξ => ?_)
  rw [noise_expand n L, noise_expand n M]
  simp only [hd, h1, h2]

/-- `ξ ↦ Re tr(H A(ξ))`. -/
def ellH (H : Matrix (Fin n) (Fin n) ℂ) : StrongDual ℝ (Noise n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => (trace (H * gueMat n ξ)).re
      map_add' := fun ξ η => by
        simp only [gueMat_add, Matrix.mul_add, trace_add, Complex.add_re]
      map_smul' := fun c ξ => by
        simp only [gueMat_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
          RingHom.id_apply] }

theorem ellH_apply (H : Matrix (Fin n) (Fin n) ℂ) (ξ : Noise n) :
    ellH n H ξ = (trace (H * gueMat n ξ)).re := rfl

theorem ellH_diag (H : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ellH n H (Pi.single i 1, 0) = (H i i).re := by
  rw [ellH_apply, gueMat_diag, trace_mul_single]; simp

theorem ellH_re (H : Matrix (Fin n) (Fin n) ℂ) (p : UP n) :
    ellH n H (0, Pi.single p (1, 0)) = (H p.1.2 p.1.1 + H p.1.1 p.1.2).re := by
  rw [ellH_apply, gueMat_re, Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single]; simp

theorem ellH_im (H : Matrix (Fin n) (Fin n) ℂ) (p : UP n) :
    ellH n H (0, Pi.single p (0, 1)) = (H p.1.2 p.1.1 * Complex.I - H p.1.1 p.1.2 * Complex.I).re := by
  rw [ellH_apply, gueMat_im, Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single]
  simp [sub_eq_add_neg, mul_comm]

/-- The sum over all pairs is the diagonal plus both orders of the pairs `i < j`. -/
theorem sum_split_UP (f : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ p : UP n, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
  classical
  have hsub : ∀ g : Fin n × Fin n → ℝ, ∑ p : UP n, g p.1
      = ∑ q ∈ univ.filter (fun q : Fin n × Fin n => q.1 < q.2), g q := by
    intro g
    rw [Finset.sum_subtype (univ.filter (fun q : Fin n × Fin n => q.1 < q.2))
      (p := fun q : Fin n × Fin n => q.1 < q.2) (fun q => by simp) g]
  have hswap : ∑ q ∈ univ.filter (fun q : Fin n × Fin n => q.2 < q.1), f q.1 q.2
      = ∑ q ∈ univ.filter (fun q : Fin n × Fin n => q.1 < q.2), f q.2 q.1 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap (by simp) (by simp) (by simp) (by simp) ?_
    intro q _; simp
  have hdiag : ∑ q ∈ univ.filter (fun q : Fin n × Fin n => ¬ q.1 < q.2 ∧ ¬ q.2 < q.1),
      f q.1 q.2 = ∑ i, f i i := by
    have : univ.filter (fun q : Fin n × Fin n => ¬ q.1 < q.2 ∧ ¬ q.2 < q.1)
        = univ.image (fun i => (i, i)) := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, not_lt]
      constructor
      · intro h; exact ⟨i, rfl, le_antisymm h.2 h.1⟩
      · rintro ⟨k, rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
    rw [this, Finset.sum_image (by intro x _ y _ h; simpa using h)]
  have htot : ∑ i, ∑ j, f i j = ∑ q : Fin n × Fin n, f q.1 q.2 := by
    rw [← Finset.sum_product']; rfl
  rw [htot, Finset.sum_add_distrib, hsub (fun q => f q.1 q.2), hsub (fun q => f q.2 q.1),
    ← Finset.sum_filter_add_sum_filter_not univ (fun q : Fin n × Fin n => q.1 < q.2)]
  rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun q : Fin n × Fin n => ¬ q.1 < q.2)
    (fun q : Fin n × Fin n => q.2 < q.1), Finset.filter_filter, Finset.filter_filter]
  have e1 : univ.filter (fun q : Fin n × Fin n => ¬ q.1 < q.2 ∧ q.2 < q.1)
      = univ.filter (fun q : Fin n × Fin n => q.2 < q.1) := by
    ext q; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨not_lt.2 h.le, h⟩
  rw [e1, hswap, hdiag]
  ring

/-- Squared Frobenius norm. -/
def frob (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem gueVarV_ellH (s : ℝ≥0) {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    gueVarV n s (ellH n H) = s * frob n H := by
  unfold gueVarV frob
  rw [sum_split_UP n (fun i j => ‖H i j‖ ^ 2), mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [ellH_diag, ellH_re, ellH_im]
  have hc : ∀ i j, H j i = (starRingEnd ℂ) (H i j) := by
    intro i j
    have := congrFun (congrFun hH j) i
    rw [Matrix.conjTranspose_apply] at this
    rw [← this]; rfl
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    have him : (H i i).im = 0 := by
      have := hc i i
      have h2 := congrArg Complex.im this
      rw [Complex.conj_im] at h2
      linarith
    rw [← Complex.sq_norm_sub_sq_im, him]; ring
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hc p.1.1 p.1.2]
    have h1 := Complex.sq_norm (H p.1.1 p.1.2)
    have h2 := Complex.sq_norm ((starRingEnd ℂ) (H p.1.1 p.1.2))
    rw [Complex.normSq_apply] at h1 h2
    rw [h1, h2]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    ring


/-- The Hermitian matrix representing a linear functional of the noise. -/
def HL (L : StrongDual ℝ (Noise n)) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if h : i < j then ⟨L (0, Pi.single ⟨(i, j), h⟩ (1, 0)) / 2, L (0, Pi.single ⟨(i, j), h⟩ (0, 1)) / 2⟩
  else if h' : j < i then
    ⟨L (0, Pi.single ⟨(j, i), h'⟩ (1, 0)) / 2, -(L (0, Pi.single ⟨(j, i), h'⟩ (0, 1)) / 2)⟩
  else (L (Pi.single i 1, 0) : ℂ)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_53

private theorem wm__gh_jkivilin_536f7510_53 : True := trivial

theorem HL_herm (L : StrongDual ℝ (Noise n)) : (HL n L).IsHermitian := by
  funext i j
  simp only [Matrix.conjTranspose_apply, HL]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dif_neg (lt_asymm h), dif_pos h, dif_pos h]
    apply Complex.ext <;> simp
  · rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
    simp
  · rw [dif_pos h, dif_neg (lt_asymm h), dif_pos h]
    apply Complex.ext <;> simp

theorem ellH_HL (L : StrongDual ℝ (Noise n)) : ellH n (HL n L) = L := by
  apply dual_ext
  · intro i; rw [ellH_diag]; simp [HL]
  · intro p
    obtain ⟨⟨a, c⟩, hac⟩ := p
    rw [ellH_re]
    simp only [HL]
    rw [dif_neg (lt_asymm hac), dif_pos hac, dif_pos hac]
    simp only [Complex.add_re]
    ring
  · intro p
    obtain ⟨⟨a, c⟩, hac⟩ := p
    rw [ellH_im]
    simp only [HL]
    rw [dif_neg (lt_asymm hac), dif_pos hac, dif_pos hac]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring

/-- The noise of a matrix (diagonal real parts, upper-triangle real and imaginary parts). -/
def noiseOfL : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Noise n where
  toFun M := (fun i => (M i i).re, fun p => ((M p.1.1 p.1.2).re, (M p.1.1 p.1.2).im))
  map_add' M N := by
    ext <;> simp
  map_smul' c M := by
    ext <;> simp

theorem gueMat_noiseOf {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    gueMat n (noiseOfL n M) = M := by
  funext i j
  have hc : ∀ i j, M j i = (starRingEnd ℂ) (M i j) := by
    intro i j
    have := congrFun (congrFun hM j) i
    rw [Matrix.conjTranspose_apply] at this
    rw [← this]; rfl
  simp only [gueMat, noiseOfL, LinearMap.coe_mk, AddHom.coe_mk]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dif_pos h]
  · rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
    apply Complex.ext
    · simp
    · have h2 := congrArg Complex.im (hc i i)
      rw [Complex.conj_im] at h2
      simp only [Complex.ofReal_im]
      linarith
  · rw [dif_neg (lt_asymm h), dif_pos h, hc j i]
    apply Complex.ext <;> simp

/-- Conjugation `A ↦ U A Uᴴ` on the noise. -/
def conjL (U : Matrix (Fin n) (Fin n) ℂ) : Noise n →L[ℝ] Noise n :=
  LinearMap.toContinuousLinearMap
    ((noiseOfL n).comp
      { toFun := fun ξ => U * gueMat n ξ * Uᴴ
        map_add' := fun ξ η => by rw [gueMat_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c ξ => by
          rw [gueMat_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
          rfl })

theorem gueMat_herm_conj (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Noise n) :
    (U * gueMat n ξ * Uᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (gueMat_herm n ξ).eq, Matrix.mul_assoc]

theorem gueMat_conjL (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Noise n) :
    gueMat n (conjL n U ξ) = U * gueMat n ξ * Uᴴ :=
  gueMat_noiseOf n (gueMat_herm_conj n U ξ)

theorem ellH_comp_conjL (H U : Matrix (Fin n) (Fin n) ℂ) :
    (ellH n H).comp (conjL n U) = ellH n (Uᴴ * H * U) := by
  refine ContinuousLinearMap.ext (fun ξ => ?_)
  rw [ContinuousLinearMap.comp_apply, ellH_apply, ellH_apply, gueMat_conjL]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

theorem frob_eq_trace (A : Matrix (Fin n) (Fin n) ℂ) : frob n A = (trace (Aᴴ * A)).re := by
  unfold frob
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.conjTranspose_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem frob_conj {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) : frob n (Uᴴ * H * U) = frob n H := by
  have h1 : U * Uᴴ = 1 := by
    have := Unitary.mul_star_self_of_mem hU; rwa [Matrix.star_eq_conjTranspose] at this
  have h2 : ∀ X : Matrix (Fin n) (Fin n) ℂ, U * (Uᴴ * X) = X := by
    intro X; rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have key : trace ((Uᴴ * H * U)ᴴ * (Uᴴ * H * U)) = trace (Hᴴ * H) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, h2]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [frob_eq_trace, frob_eq_trace, key]

/-- **Unitary invariance of the Gaussian Hermitian matrix.** -/
theorem conjL_preserving (s : ℝ≥0) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (conjL n U) (gueMeasureV n s) (gueMeasureV n s) := by
  refine ⟨(conjL n U).continuous.measurable, ?_⟩
  have : IsProbabilityMeasure ((gueMeasureV n s).map (conjL n U)) := by infer_instance
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_gueV, charFunDual_gueV]
  congr 3
  conv_lhs => rw [← ellH_HL n L]
  rw [ellH_comp_conjL]
  have hH := HL_herm n L
  have hH' : (Uᴴ * HL n L * U).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH.eq, Matrix.mul_assoc]
  rw [gueVarV_ellH n s hH', frob_conj n hU, ← gueVarV_ellH n s hH, ellH_HL]

end GUEV

end GUEInvariance

section FirstColumn


section Split

variable (n : ℕ)

/-- First row/column of a Gaussian Hermitian matrix of size `n + 1`: the corner and the
column below it. -/
abbrev First := ℝ × (Fin n → ℝ × ℝ)

def firstMeasure (s : ℝ≥0) : Measure (First n) :=
  (gaussianReal 0 s).prod (Measure.pi fun _ : Fin n => (gaussianReal 0 (s / 2)).prod
    (gaussianReal 0 (s / 2)))

instance (s : ℝ≥0) : IsProbabilityMeasure (firstMeasure n s) := by
  unfold firstMeasure; infer_instance

/-- Splitting the noise of size `n + 1` into the first row/column and the minor. -/
def splitL : Noise (n + 1) →L[ℝ] First n × Noise n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => ((ξ.1 0, fun j => ξ.2 ⟨(0, j.succ), Fin.succ_pos j⟩),
        (fun i => ξ.1 i.succ, fun p => ξ.2 ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.2 p.2⟩))
      map_add' := fun ξ η => rfl
      map_smul' := fun c ξ => rfl }

theorem splitL_apply (ξ : Noise (n + 1)) : splitL n ξ =
    ((ξ.1 0, fun j => ξ.2 ⟨(0, j.succ), Fin.succ_pos j⟩),
      (fun i => ξ.1 i.succ, fun p => ξ.2 ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.2 p.2⟩)) :=
  rfl

/-- Embedding of the index pairs. -/
def upEmb : Fin n ⊕ UP n → UP (n + 1)
  | Sum.inl j => ⟨(0, j.succ), Fin.succ_pos j⟩
  | Sum.inr p => ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.2 p.2⟩

theorem upEmb_bij : Function.Bijective (upEmb n) := by
  constructor
  · rintro (j | ⟨⟨a, c⟩, h⟩) (j' | ⟨⟨a', c'⟩, h'⟩) hq <;>
      simp only [upEmb, Subtype.mk.injEq, Prod.mk.injEq] at hq
    · rw [Fin.succ_inj.1 hq.2]
    · exact absurd hq.1.symm (Fin.succ_ne_zero _)
    · exact absurd hq.1 (Fin.succ_ne_zero _)
    · obtain ⟨h1, h2⟩ := hq
      have e1 := Fin.succ_inj.1 h1
      have e2 := Fin.succ_inj.1 h2
      subst e1; subst e2; rfl
  · rintro ⟨⟨a, c⟩, h⟩
    have hc : c ≠ 0 := by
      intro hc; rw [hc] at h; exact absurd h (Fin.not_lt_zero _)
    obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.2 hc
    by_cases ha : a = 0
    · subst ha; exact ⟨Sum.inl c', rfl⟩
    · obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.2 ha
      exact ⟨Sum.inr ⟨(a', c'), Fin.succ_lt_succ_iff.1 h⟩, rfl⟩

theorem sum_UP_succ (g : UP (n + 1) → ℝ) :
    ∑ q, g q = ∑ j : Fin n, g (upEmb n (Sum.inl j)) + ∑ p : UP n, g (upEmb n (Sum.inr p)) := by
  rw [← Fintype.sum_sum_type (fun x => g (upEmb n x))]
  exact (Fintype.sum_bijective (upEmb n) (upEmb_bij n) _ _ (fun x => rfl)).symm

theorem single_upEmb_inl (j : Fin n) (v : ℝ × ℝ) :
    splitL n (0, Pi.single (upEmb n (Sum.inl j)) v) = ((0, Pi.single j v), 0) := by
  rw [splitL_apply]
  ext k <;> simp [Pi.single_apply, upEmb, Subtype.ext_iff, Prod.ext_iff, Fin.succ_ne_zero]

theorem single_upEmb_inr (p : UP n) (v : ℝ × ℝ) :
    splitL n (0, Pi.single (upEmb n (Sum.inr p)) v) = (0, (0, Pi.single p v)) := by
  rw [splitL_apply]
  ext k <;> simp [Pi.single_apply, upEmb, Subtype.ext_iff, Prod.ext_iff, Fin.succ_ne_zero]

theorem single_d0 : splitL n (Pi.single 0 1, 0) = ((1, 0), 0) := by
  rw [splitL_apply]
  ext k <;> simp [Fin.succ_ne_zero]

theorem single_ds (k : Fin n) : splitL n (Pi.single k.succ 1, 0) = (0, (Pi.single k 1, 0)) := by
  rw [splitL_apply]
  ext i <;> simp [Pi.single_apply, (Fin.succ_ne_zero k).symm]

/-- Variance of a linear functional of the first row/column. -/
def firstVar (s : ℝ≥0) (M : StrongDual ℝ (First n)) : ℝ :=
  (s : ℝ) * M (1, 0) ^ 2 +
    ∑ j : Fin n, ((s : ℝ) / 2) * (M (0, Pi.single j (1, 0)) ^ 2 + M (0, Pi.single j (0, 1)) ^ 2)

theorem charFunDual_first (s : ℝ≥0) (M : StrongDual ℝ (First n)) :
    charFunDual (firstMeasure n s) M = Complex.exp (-(firstVar n s M / 2) : ℝ) := by
  unfold firstMeasure
  rw [charFunDual_prod, charFunDual_pi, charFunDual_real, charFun_gaussianReal]
  simp_rw [charFunDual_gauss2]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  unfold firstVar
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.single_apply, NNReal.coe_div,
    NNReal.coe_ofNat]
  push_cast
  simp only [mul_zero, zero_mul, zero_sub]
  rw [add_div, Finset.sum_div, neg_add, ← Finset.sum_neg_distrib]

/-- **The first row/column and the minor are independent**, the minor being the Gaussian
Hermitian matrix of size `n` with the same variances. -/
theorem splitL_preserving (s : ℝ≥0) :
    MeasurePreserving (splitL n) (gueMeasureV (n + 1) s)
      ((firstMeasure n s).prod (gueMeasureV n s)) := by
  refine ⟨(splitL n).continuous.measurable, ?_⟩
  have : IsProbabilityMeasure ((gueMeasureV (n + 1) s).map (splitL n)) := by infer_instance
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_gueV, charFunDual_prod, charFunDual_first, charFunDual_gueV,
    ← Complex.exp_add]
  congr 1
  have hv : gueVarV (n + 1) s (L.comp (splitL n))
      = firstVar n s (L.comp (ContinuousLinearMap.inl ℝ (First n) (Noise n)))
        + gueVarV n s (L.comp (ContinuousLinearMap.inr ℝ (First n) (Noise n))) := by
    unfold gueVarV firstVar
    rw [Fin.sum_univ_succ, sum_UP_succ n]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, single_d0, single_ds, single_upEmb_inl, single_upEmb_inr]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_54
    ring
  rw [hv]
  push_cast
  ring_nf

private theorem wm__gh_jkivilin_536f7510_54 : True := trivial

theorem gueMat_00 (ξ : Noise (n + 1)) : gueMat (n + 1) ξ 0 0 = ((splitL n ξ).1.1 : ℂ) := by
  simp [gueMat, splitL_apply]

theorem gueMat_0s (ξ : Noise (n + 1)) (j : Fin n) :
    gueMat (n + 1) ξ 0 j.succ = ⟨((splitL n ξ).1.2 j).1, ((splitL n ξ).1.2 j).2⟩ := by
  simp only [gueMat, splitL_apply]
  rw [dif_pos (Fin.succ_pos j)]

theorem gueMat_s0 (ξ : Noise (n + 1)) (j : Fin n) :
    gueMat (n + 1) ξ j.succ 0 = ⟨((splitL n ξ).1.2 j).1, -((splitL n ξ).1.2 j).2⟩ := by
  simp only [gueMat, splitL_apply]
  rw [dif_neg (Fin.not_lt_zero _), dif_pos (Fin.succ_pos j)]

theorem gueMat_ss (ξ : Noise (n + 1)) (i j : Fin n) :
    gueMat (n + 1) ξ i.succ j.succ = gueMat n (splitL n ξ).2 i j := by
  simp only [gueMat, splitL_apply, Fin.succ_lt_succ_iff]

end Split

section Chi

/-- `E exp(-λ X²) = (1 + 2λv)^{-1/2}` for `X ~ N(0, v)`. -/
theorem gauss_exp_sq {v : ℝ≥0} (hv : 0 < (v : ℝ)) {l : ℝ} (hl : 0 ≤ l) :
    ∫ x, Real.exp (-l * x ^ 2) ∂(gaussianReal 0 v) = (Real.sqrt (1 + 2 * l * v))⁻¹ := by
  have hv0 : v ≠ 0 := by intro h; rw [h] at hv; simp at hv
  rw [integral_gaussianReal_eq_integral_smul hv0]
  have : ∀ x, gaussianPDFReal 0 v x • Real.exp (-l * x ^ 2)
      = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(l + 1 / (2 * v)) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [this]
  rw [integral_const_mul, integral_gaussian]
  have h1 : 0 < l + 1 / (2 * v) := by positivity
  have h2 : 0 < 2 * Real.pi * v := by positivity
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 h2.le), ← Real.sqrt_inv]
  congr 1
  field_simp
  ring

/-- **Lower tail of a sum of squared Gaussians** (Chernoff): for `2m` independent `N(0, v)`
coordinates and `l ≥ 0`, `P(Σ ≤ t) ≤ exp(l t) (1 + 2 l v)^{-m}`. -/
theorem chi_lower (m : ℕ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) {l : ℝ} (hl : 0 ≤ l) (t : ℝ) :
    (Measure.pi fun _ : Fin m => (gaussianReal 0 v).prod (gaussianReal 0 v)).real
      {p | ∑ j, ((p j).1 ^ 2 + (p j).2 ^ 2) ≤ t}
      ≤ Real.exp (l * t) * ((1 + 2 * l * v) ^ m)⁻¹ := by
  set μ := Measure.pi fun _ : Fin m => (gaussianReal 0 v).prod (gaussianReal 0 v) with hμ
  set X : (Fin m → ℝ × ℝ) → ℝ := fun p => -∑ j, ((p j).1 ^ 2 + (p j).2 ^ 2) with hX
  have hset : {p : Fin m → ℝ × ℝ | ∑ j, ((p j).1 ^ 2 + (p j).2 ^ 2) ≤ t} = {p | -t ≤ X p} := by
    ext p; simp only [hX, Set.mem_setOf_eq, neg_le_neg_iff]
  have hXm : Measurable X := by
    simp only [hX]; fun_prop
  have hint : Integrable (fun p => Real.exp (l * X p)) μ := by
    refine Integrable.of_bound (hXm.const_mul l).exp.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall (fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ ∑ j, ((p j).1 ^ 2 + (p j).2 ^ 2) := Finset.sum_nonneg (fun j _ => by positivity)
    simp only [hX]; nlinarith
  have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := X) (-t) hl hint
  rw [hset]
  refine h.trans (le_of_eq ?_)
  have hmgf : mgf X μ l = ((1 + 2 * l * v) ^ m)⁻¹ := by
    unfold mgf
    have : ∀ p : Fin m → ℝ × ℝ, Real.exp (l * X p)
        = ∏ j, (Real.exp (-l * (p j).1 ^ 2) * Real.exp (-l * (p j).2 ^ 2)) := by
      intro p
      simp only [hX, ← Real.exp_add, ← Real.exp_sum]
      congr 1
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_); ring
    simp_rw [this]
    rw [hμ, integral_fintype_prod_eq_prod (f := fun _ (q : ℝ × ℝ) =>
      Real.exp (-l * q.1 ^ 2) * Real.exp (-l * q.2 ^ 2))]
    simp_rw [integral_prod_mul (fun x : ℝ => Real.exp (-l * x ^ 2))
      (fun y : ℝ => Real.exp (-l * y ^ 2)), gauss_exp_sq hv hl]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow,
      ← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [hmgf]
  congr 2
  ring

end Chi

end FirstColumn

section TopTest


section Top3

variable {n : ℕ}

theorem eig_le_top {b : ℕ} (hb : 2 ≤ b) {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian)
    (j : Fin b) : hA.eigenvalues j ≤ hA.eigenvalues₀ (kTop hb) := by
  have hle : kTop hb ≤ (eEnum b).symm j := by
    rw [Fin.le_def]; show 0 ≤ _; omega
  have := hA.eigenvalues₀_antitone hle
  rw [← eigenvalues_eEnum hA, Equiv.apply_symm_apply] at this
  exact this

/-- A vector with `x* A x ≥ ‖x‖² > 0` forces `λ1 ≥ 1`. -/
theorem top_of_test {b : ℕ} (hb : 2 ≤ b) {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian)
    {x : Fin b → ℂ} (hx : 0 < nsq x) (hq : nsq x ≤ qf A x) : 1 ≤ hA.eigenvalues₀ (kTop hb) := by
  have h1 : qf A x ≤ hA.eigenvalues₀ (kTop hb) * nsq x := by
    rw [qf_eigen hA, ← eig_parseval hA x, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    exact mul_le_mul_of_nonneg_right (eig_le_top hb hA j) (by positivity)
  by_contra h
  have h := not_le.1 h
  have : hA.eigenvalues₀ (kTop hb) * nsq x < 1 * nsq x := mul_lt_mul_of_pos_right h hx
  linarith

theorem qf_low_of_bnd {b : ℕ} {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian)
    (h4 : ∀ i, |hA.eigenvalues i| ≤ 4) (x : Fin b → ℂ) : -4 * nsq x ≤ qf A x := by
  rw [qf_eigen hA, ← eig_parseval hA x, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  exact mul_le_mul_of_nonneg_right (neg_le_of_abs_le (h4 j)) (by positivity)

theorem dot_mulVec_expand {m : Type} [Fintype m] (A : Matrix m m ℂ) (x : m → ℂ) :
    star x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, (starRingEnd ℂ) (x i) * A i j * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- Block expansion of the quadratic form along the first coordinate. -/
theorem qf_cons (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (y : Fin n → ℂ) :
    qf A (Fin.cons 1 y) = (A 0 0).re + (∑ j, A 0 j.succ * y j).re
      + (∑ i, (starRingEnd ℂ) (y i) * A i.succ 0).re + qf (A.submatrix Fin.succ Fin.succ) y := by
  unfold qf
  rw [dot_mulVec_expand, dot_mulVec_expand, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_one, one_mul, mul_one,
    Matrix.submatrix_apply, Complex.add_re, Finset.sum_add_distrib, Complex.re_sum]
  ring

theorem dot_herm {m : Type} [Fintype m] [DecidableEq m] {B : Matrix m m ℂ} (hB : B.IsHermitian) (x y : m → ℂ) :
    star x ⬝ᵥ (B *ᵥ y) = star (B *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hB.eq]

theorem dot_self_qf {m : Type} [Fintype m] [DecidableEq m] {B : Matrix m m ℂ} (hB : B.IsHermitian) (x : m → ℂ) :
    star x ⬝ᵥ (B *ᵥ x) = ((qf B x : ℝ) : ℂ) := by
  have h : (starRingEnd ℂ) (star x ⬝ᵥ (B *ᵥ x)) = star x ⬝ᵥ (B *ᵥ x) := by
    rw [← star_dot_swap, dot_herm hB]
  apply Complex.ext
  · rfl
  · have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem dot_self_nsq {m : Type} [Fintype m] (x : m → ℂ) : star x ⬝ᵥ x = ((nsq x : ℝ) : ℂ) := by
  unfold dotProduct nsq
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.star_apply, RCLike.star_def]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

theorem qf_cons0 (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (y : Fin n → ℂ) :
    qf A (Fin.cons 0 y) = qf (A.submatrix Fin.succ Fin.succ) y := by
  unfold qf
  rw [dot_mulVec_expand, dot_mulVec_expand, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_zero, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, Matrix.submatrix_apply]

theorem nsq_cons (x0 : ℂ) (y : Fin n → ℂ) : nsq (Fin.cons x0 y : Fin (n + 1) → ℂ)
    = ‖x0‖ ^ 2 + nsq y := by
  unfold nsq; rw [Fin.sum_univ_succ]; simp

theorem dot_lin (c d : ℝ) (u v x : Fin n → ℂ) :
    star ((c : ℂ) • u + (d : ℂ) • v) ⬝ᵥ x = (c : ℂ) * (star u ⬝ᵥ x) + (d : ℂ) * (star v ⬝ᵥ x) := by
  rw [star_add, add_dotProduct, star_smul, star_smul, smul_dotProduct, smul_dotProduct]
  simp [Complex.conj_ofReal]

theorem dot_lin_right (c d : ℝ) (u v x : Fin n → ℂ) :
    star x ⬝ᵥ ((c : ℂ) • u + (d : ℂ) • v) = (c : ℂ) * (star x ⬝ᵥ u) + (d : ℂ) * (star x ⬝ᵥ v) := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- Unit vector along `w`. -/
def uOf (w : Fin n → ℂ) : Fin n → ℂ := (((Real.sqrt (nsq w))⁻¹ : ℝ) : ℂ) • w

/-- The part of `B u` orthogonal to `u`. -/
def vOf (B : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) : Fin n → ℂ :=
  B *ᵥ u - ((qf B u : ℝ) : ℂ) • u

theorem nsq_smul_real (c : ℝ) (x : Fin n → ℂ) : nsq ((c : ℂ) • x) = c ^ 2 * nsq x := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem nsq_uOf {w : Fin n → ℂ} (hw : 0 < nsq w) : nsq (uOf w) = 1 := by
  unfold uOf
  rw [nsq_smul_real, inv_pow, Real.sq_sqrt hw.le, inv_mul_cancel₀ hw.ne']

theorem w_eq {w : Fin n → ℂ} (hw : 0 < nsq w) :
    w = ((Real.sqrt (nsq w) : ℝ) : ℂ) • uOf w := by
  unfold uOf
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hw).ne', Complex.ofReal_one,
    one_smul]

/-- **Three-vector test for `λ1 ≥ 1`.** For a Hermitian `A` of size `n + 1` with all eigenvalues
`≥ -4` (as a quadratic-form bound), corner `a`, column `w` below it and minor `B`: if
`‖w‖² ≥ 9/10`, `|a| ≤ 1/100`, `|u* B u| ≤ 1/100` and `‖B u - (u* B u) u‖² ≥ 9/10` for
`u = w / ‖w‖`, then the vector `(1, (11/10) u + (1/5) v)` has `x* A x ≥ ‖x‖² > 0`. -/
theorem test3 {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : A.IsHermitian)
    (hlow : ∀ x, -4 * nsq x ≤ qf A x)
    (hw : 9 / 10 ≤ nsq (fun j : Fin n => A j.succ 0)) (ha : |(A 0 0).re| ≤ 1 / 100)
    (hα : |qf (A.submatrix Fin.succ Fin.succ) (uOf fun j : Fin n => A j.succ 0)| ≤ 1 / 100)
    (hv : 9 / 10 ≤ nsq (vOf (A.submatrix Fin.succ Fin.succ) (uOf fun j : Fin n => A j.succ 0))) :
    ∃ x : Fin (n + 1) → ℂ, 0 < nsq x ∧ nsq x ≤ qf A x := by
  set w : Fin n → ℂ := fun j : Fin n => A j.succ 0 with hwdef
  set B := A.submatrix Fin.succ Fin.succ with hBdef
  have hB : B.IsHermitian := hA.submatrix Fin.succ
  have hw0 : 0 < nsq w := by linarith
  set u := uOf w with hu
  set α := qf B u with hαdef
  set v := vOf B u with hvdef
  set r := Real.sqrt (nsq w) with hr
  have hr94 : 47 / 50 ≤ r := by
    rw [hr]; apply Real.le_sqrt_of_sq_le; linarith
  have hu1 : nsq u = 1 := nsq_uOf hw0
  have huu : star u ⬝ᵥ u = 1 := by rw [dot_self_nsq, hu1]; simp
  have hwu : w = (r : ℂ) • u := w_eq hw0
  have hBu : B *ᵥ u = v + (α : ℂ) • u := by rw [hvdef, vOf]; abel
  have huv : star u ⬝ᵥ v = 0 := by
    rw [hvdef, vOf, dotProduct_sub, dotProduct_smul, huu, dot_self_qf hB, smul_eq_mul, mul_one]
    simp [hαdef]
  have hvu : star v ⬝ᵥ u = 0 := by rw [star_dot_swap, huv, map_zero]
  have huBv : star u ⬝ᵥ (B *ᵥ v) = ((nsq v : ℝ) : ℂ) := by
    rw [dot_herm hB, hBu, star_add, add_dotProduct, star_smul, smul_dotProduct, huv, smul_zero,
      add_zero, dot_self_nsq]
  have hvBu : star v ⬝ᵥ (B *ᵥ u) = ((nsq v : ℝ) : ℂ) := by
    rw [dot_herm hB, star_dot_swap, huBv, Complex.conj_ofReal]
  have huBu : star u ⬝ᵥ (B *ᵥ u) = (α : ℂ) := dot_self_qf hB u
  have hvBv : star v ⬝ᵥ (B *ᵥ v) = ((qf B v : ℝ) : ℂ) := dot_self_qf hB v
  have hvv : star v ⬝ᵥ v = ((nsq v : ℝ) : ℂ) := dot_self_nsq v
  set c2 : ℝ := 11 / 10
  set c3 : ℝ := 1 / 5
  set y : Fin n → ℂ := (c2 : ℂ) • u + (c3 : ℂ) • v with hy
  have hyy : star y ⬝ᵥ y = ((c2 ^ 2 + c3 ^ 2 * nsq v : ℝ) : ℂ) := by
    rw [hy, dot_lin, dot_lin_right, dot_lin_right, huu, huv, hvu, hvv]
    push_cast; ring
  have hyw : star y ⬝ᵥ w = ((c2 * r : ℝ) : ℂ) := by
    rw [hy, dot_lin, hwu, dotProduct_smul, dotProduct_smul, huu, hvu]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_55
    simp only [smul_eq_mul]; push_cast; ring
  have hyBy : star y ⬝ᵥ (B *ᵥ y) = ((c2 ^ 2 * α + 2 * c2 * c3 * nsq v + c3 ^ 2 * qf B v : ℝ) : ℂ) := by
    rw [hy, dot_lin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dot_lin_right,
      dot_lin_right, huBu, huBv, hvBu, hvBv]
    push_cast; ring
  have hnsqy : nsq y = c2 ^ 2 + c3 ^ 2 * nsq v := by
    have := dot_self_nsq y
    rw [hyy] at this
    exact_mod_cast this.symm
  have hqfy : qf B y = c2 ^ 2 * α + 2 * c2 * c3 * nsq v + c3 ^ 2 * qf B v := by
    show (star y ⬝ᵥ (B *ᵥ y)).re = _
    rw [hyBy, Complex.ofReal_re]
  have hcross1 : (∑ i, (starRingEnd ℂ) (y i) * A i.succ 0) = star y ⬝ᵥ w := rfl
  have hcross2 : (∑ j, A 0 j.succ * y j) = (starRingEnd ℂ) (star y ⬝ᵥ w) := by
    rw [← star_dot_swap]
    unfold dotProduct
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have := congrFun (congrFun hA 0) j.succ
    rw [Matrix.conjTranspose_apply] at this
    rw [← this, hwdef]
    simp only [Pi.star_apply, RCLike.star_def]
  have hBv : -4 * nsq v ≤ qf B v := by
    have := hlow (Fin.cons 0 v)
    rwa [qf_cons0, nsq_cons, norm_zero, sq, mul_zero, zero_add] at this
  refine ⟨Fin.cons 1 y, ?_, ?_⟩
  · rw [nsq_cons, norm_one]
    have : 0 ≤ nsq y := Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  · rw [nsq_cons, norm_one, qf_cons, hcross1, hcross2, hyw, Complex.conj_ofReal, Complex.ofReal_re,
      hnsqy]
    rw [← hBdef, hqfy]
    have hN : 9 / 10 ≤ nsq v := hv
    have hα' : -(1 / 100) ≤ α := (abs_le.1 hα).1
    have ha' : -(1 / 100) ≤ (A 0 0).re := (abs_le.1 ha).1
    simp only [c2, c3] at *
    nlinarith

end Top3

end TopTest

section TopTails

open scoped InnerProductSpace

section TopProb

private theorem wm__gh_jkivilin_536f7510_55 : True := trivial

theorem noiseOf_gueMat (n : ℕ) (ξ : Noise n) : noiseOfL n (gueMat n ξ) = ξ := by
  obtain ⟨d, o⟩ := ξ
  simp only [noiseOfL, LinearMap.coe_mk, AddHom.coe_mk, gueMat]
  ext i
  · simp
  · show (if h : i.1.1 < i.1.2 then _ else _ : ℂ).re = _
    rw [dif_pos i.2]
  · show (if h : i.1.1 < i.1.2 then _ else _ : ℂ).im = _
    rw [dif_pos i.2]

theorem measurableEmbedding_gueMat (n : ℕ) : MeasurableEmbedding (gueMat n) := by
  have hrange : Set.range (gueMat n) = {A | A.IsHermitian} := by
    ext A
    constructor
    · rintro ⟨ξ, rfl⟩; exact gueMat_herm n ξ
    · intro hA; exact ⟨noiseOfL n A, gueMat_noiseOf n hA⟩
  have hm : Measurable (noiseOfL n) := by
    simp only [noiseOfL, LinearMap.coe_mk, AddHom.coe_mk]
    fun_prop
  refine MeasurableEmbedding.of_measurable_inverse (measurable_gueMat n) ?_ hm (noiseOf_gueMat n)
  rw [hrange]; exact measurableSet_herm n

/-- The law of the Gaussian matrix evaluated on any set of matrices. -/
theorem gueLaw_apply (b : ℕ) (S : Set (Matrix (Fin b) (Fin b) ℂ)) :
    gueLaw b S = gueMeasure b (gueMat b ⁻¹' S) :=
  (measurableEmbedding_gueMat b).map_apply _ S

theorem qf_eq_ellH (n : ℕ) (u : Fin n → ℂ) (ξ : Noise n) :
    qf (gueMat n ξ) u = ellH n (vecMulVec u (star u)) ξ := by
  rw [ellH_apply]
  unfold qf
  rw [dot_mulVec_expand, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, RCLike.star_def]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem outer_herm (n : ℕ) (u : Fin n → ℂ) : (vecMulVec u (star u)).IsHermitian := by
  funext i j
  simp [vecMulVec_apply, mul_comm]

theorem frob_outer (n : ℕ) (u : Fin n → ℂ) : frob n (vecMulVec u (star u)) = nsq u ^ 2 := by
  unfold frob nsq
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp [vecMulVec_apply, mul_pow]

/-- `x* A x` at a unit vector, for the Gaussian matrix with variance `s`. -/
theorem qf_tailV (n : ℕ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) {u : Fin n → ℂ} (hu : nsq u = 1) {t : ℝ}
    (ht : 0 ≤ t) :
    gueMeasureV n s {ξ | t ≤ |qf (gueMat n ξ) u|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * s)))) := by
  have hpre : {ξ | t ≤ |qf (gueMat n ξ) u|} = (ellH n (vecMulVec u (star u))) ⁻¹' {y | t ≤ |y|} := by
    ext ξ; simp only [Set.mem_setOf_eq, Set.mem_preimage, qf_eq_ellH]
  have hv : ((gueVarVN n s (ellH n (vecMulVec u (star u))) : ℝ≥0) : ℝ) = s := by
    show gueVarV n s _ = s
    rw [gueVarV_ellH n s (outer_herm n u), frob_outer, hu]; ring
  have hm : MeasurableSet {y : ℝ | t ≤ |y|} := measurableSet_le measurable_const continuous_abs.measurable
  rw [hpre, ← ofReal_measureReal, ← map_measureReal_apply (ellH n _).continuous.measurable hm,
    gue_linear_lawV]
  apply ENNReal.ofReal_le_ofReal
  have := gauss_abs_tail (v := gueVarVN n s (ellH n (vecMulVec u (star u)))) (by rw [hv]; exact hs) ht
  rwa [hv] at this


/-- A unitary matrix whose first column is a given unit vector. -/
theorem exists_unitary_col (m : ℕ) {u : Fin (m + 1) → ℂ} (hu : nsq u = 1) :
    ∃ W ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ, W *ᵥ Pi.single 0 1 = u := by
  classical
  set v : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) := fun _ => WithLp.toLp 2 u
  have hn : ‖WithLp.toLp 2 u‖ = 1 := by
    have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin (m + 1)))
    have : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by rw [h]; exact hu
    have h0 : 0 ≤ ‖WithLp.toLp 2 u‖ := norm_nonneg _
    nlinarith
  have hon : Orthonormal ℂ (({0} : Set (Fin (m + 1))).restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    rw [if_pos rfl]
    show ⟪WithLp.toLp 2 u, WithLp.toLp 2 u⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hn]; simp
  obtain ⟨bON, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin (m + 1))) (by simp) (v := v) (s := {0}) hon
  set W := (EuclideanSpace.basisFun (Fin (m + 1)) ℂ).toBasis.toMatrix bON with hW
  refine ⟨W, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self _ _
  · rw [Matrix.mulVec_single_one]
    funext i
    rw [Matrix.col_apply, hW, Module.Basis.toMatrix_apply, hb 0 (Set.mem_singleton 0)]
    simp [v]

theorem unitary_conj_mul (n : ℕ) {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  constructor
  · have := (Matrix.mem_unitaryGroup_iff').1 hW; rwa [Matrix.star_eq_conjTranspose] at this
  · have := (Matrix.mem_unitaryGroup_iff).1 hW; rwa [Matrix.star_eq_conjTranspose] at this

theorem nsq_unitary (n : ℕ) {W : Matrix (Fin n) (Fin n) ℂ} (h : W * Wᴴ = 1) (x : Fin n → ℂ) :
    nsq (Wᴴ *ᵥ x) = nsq x := by
  have h1 := dot_self_nsq (Wᴴ *ᵥ x)
  have h2 : star (Wᴴ *ᵥ x) ⬝ᵥ (Wᴴ *ᵥ x) = star x ⬝ᵥ x := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rw [h2, dot_self_nsq] at h1
  exact_mod_cast h1.symm

/-- Conjugating by a unitary with first column `u` moves `u` to the first basis vector. -/
theorem vOf_conj (n : ℕ) {W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ) {u : Fin (n + 1) → ℂ}
    (hWu : W *ᵥ Pi.single 0 1 = u) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    nsq (vOf (Wᴴ * M * W) (Pi.single 0 1)) = nsq (vOf M u) ∧
      qf (Wᴴ * M * W) (Pi.single 0 1) = qf M u := by
  obtain ⟨h1, h2⟩ := unitary_conj_mul (n + 1) hW
  have hq : qf (Wᴴ * M * W) (Pi.single 0 1) = qf M u := by
    unfold qf
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hWu, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, hWu]
  refine ⟨?_, hq⟩
  have he : Pi.single 0 1 = Wᴴ *ᵥ u := by
    rw [← hWu, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have : vOf (Wᴴ * M * W) (Pi.single 0 1) = Wᴴ *ᵥ vOf M u := by
    unfold vOf
    rw [hq, Matrix.mulVec_sub, Matrix.mulVec_smul, ← he, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hWu]
  rw [this, nsq_unitary (n + 1) h2]


theorem sq_norm_mk (a c : ℝ) : ‖(⟨a, c⟩ : ℂ)‖ ^ 2 = a ^ 2 + c ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

/-- Column below the corner, from the first-row/column noise. -/
def wOf {n : ℕ} (f : First n) : Fin n → ℂ := fun j => ⟨(f.2 j).1, -(f.2 j).2⟩

theorem nsq_wOf {n : ℕ} (f : First n) : nsq (wOf f) = ∑ j, ((f.2 j).1 ^ 2 + (f.2 j).2 ^ 2) := by
  unfold nsq wOf
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sq_norm_mk]; ring

theorem vOf_e0 (m : ℕ) (ξ : Noise (m + 1)) :
    nsq (vOf (gueMat (m + 1) ξ) (Pi.single 0 1)) = nsq (wOf (splitL m ξ).1) := by
  have hq : qf (gueMat (m + 1) ξ) (Pi.single 0 1) = (splitL m ξ).1.1 := by
    unfold qf
    rw [Matrix.mulVec_single_one]
    simp only [dotProduct, Pi.star_apply, Pi.single_apply, Matrix.col_apply]
    simp [gueMat_00]
  unfold nsq
  rw [Fin.sum_univ_succ]
  have h0 : ‖vOf (gueMat (m + 1) ξ) (Pi.single 0 1) 0‖ = 0 := by
    unfold vOf
    rw [hq, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, gueMat_00]
    simp
  rw [h0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold vOf wOf
  rw [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, gueMat_s0]
  simp [Pi.single_apply, Fin.succ_ne_zero]

theorem measurable_nsq {n : ℕ} : Measurable (fun x : Fin n → ℂ => nsq x) := by
  unfold nsq; fun_prop

theorem measurable_vOf_gue (n : ℕ) (u : Fin n → ℂ) :
    Measurable (fun ξ : Noise n => nsq (vOf (gueMat n ξ) u)) := by
  have h1 : Measurable (fun ξ : Noise n => qf (gueMat n ξ) u) :=
    (measurable_qf_mat n u).comp (measurable_gueMat n)
  have h2 : Measurable (fun ξ : Noise n => gueMat n ξ *ᵥ u) := by
    have : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ => A *ᵥ u) := by
      unfold mulVec dotProduct; fun_prop
    exact this.comp (measurable_gueMat n)
  have h3 : Measurable (fun ξ : Noise n => vOf (gueMat n ξ) u) := by
    unfold vOf
    exact h2.sub ((Complex.continuous_ofReal.measurable.comp h1).smul_const u)
  exact measurable_nsq.comp h3

/-- **The column below the corner is long** (chi-square lower tail). -/
theorem w_tail (k : ℕ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) {l : ℝ} (hl : 0 ≤ l) :
    firstMeasure k s {f | nsq (wOf f) < 9 / 10}
      ≤ ENNReal.ofReal (Real.exp (l * (9 / 10)) * ((1 + l * s) ^ k)⁻¹) := by
  have hF : {f : First k | nsq (wOf f) < 9 / 10}
      = Set.univ ×ˢ {q : Fin k → ℝ × ℝ | ∑ j, ((q j).1 ^ 2 + (q j).2 ^ 2) < 9 / 10} := by
    ext f; simp [nsq_wOf]
  rw [hF, firstMeasure, Measure.prod_prod, measure_univ, one_mul]
  have hs2 : 0 < ((s / 2 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div]; positivity
  have hc := chi_lower k hs2 hl (9 / 10)
  have hsub : {q : Fin k → ℝ × ℝ | ∑ j, ((q j).1 ^ 2 + (q j).2 ^ 2) < 9 / 10}
      ⊆ {q | ∑ j, ((q j).1 ^ 2 + (q j).2 ^ 2) ≤ 9 / 10} := by
    intro q hq; simp only [Set.mem_setOf_eq] at hq ⊢; exact hq.le
  calc (Measure.pi fun _ : Fin k => (gaussianReal 0 (s / 2)).prod (gaussianReal 0 (s / 2)))
        {q | ∑ j, ((q j).1 ^ 2 + (q j).2 ^ 2) < 9 / 10}
      ≤ (Measure.pi fun _ : Fin k => (gaussianReal 0 (s / 2)).prod (gaussianReal 0 (s / 2)))
        {q | ∑ j, ((q j).1 ^ 2 + (q j).2 ^ 2) ≤ 9 / 10} := measure_mono hsub
    _ = ENNReal.ofReal ((Measure.pi fun _ : Fin k => (gaussianReal 0 (s / 2)).prod
          (gaussianReal 0 (s / 2))).real {q | ∑ j, ((q j).1 ^ 2 + (q j).2 ^ 2) ≤ 9 / 10}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        refine hc.trans (le_of_eq ?_)
        congr 3
        rw [NNReal.coe_div, NNReal.coe_ofNat]; ring
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_56

/-- **The part of `B u` orthogonal to `u` is long**, for a fixed unit `u` (unitary invariance and
the chi-square tail of the first column). -/
theorem v_tail (m : ℕ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) {u : Fin (m + 1) → ℂ} (hu : nsq u = 1)
    {l : ℝ} (hl : 0 ≤ l) :
    gueMeasureV (m + 1) s {ξ | nsq (vOf (gueMat (m + 1) ξ) u) < 9 / 10}
      ≤ ENNReal.ofReal (Real.exp (l * (9 / 10)) * ((1 + l * s) ^ m)⁻¹) := by
  obtain ⟨W, hW, hWu⟩ := exists_unitary_col m hu
  set E0 := {ξ : Noise (m + 1) | nsq (vOf (gueMat (m + 1) ξ) (Pi.single 0 1)) < 9 / 10} with hE0
  have hE0m : MeasurableSet E0 :=
    measurableSet_lt (measurable_vOf_gue (m + 1) _) measurable_const
  have hWs : Wᴴ ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hW
  have hpre : {ξ | nsq (vOf (gueMat (m + 1) ξ) u) < 9 / 10} = (conjL (m + 1) Wᴴ) ⁻¹' E0 := by
    ext ξ
    simp only [hE0, Set.mem_setOf_eq, Set.mem_preimage, gueMat_conjL,
      Matrix.conjTranspose_conjTranspose, (vOf_conj m hW hWu _).1]
  rw [hpre, (conjL_preserving (m + 1) s hWs).measure_preimage hE0m.nullMeasurableSet]
  have hsplit : E0 = (splitL m) ⁻¹' ({f : First m | nsq (wOf f) < 9 / 10} ×ˢ Set.univ) := by
    ext ξ
    simp only [hE0, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
      vOf_e0]
  have hFm : MeasurableSet {f : First m | nsq (wOf f) < 9 / 10} := by
    refine measurableSet_lt ?_ measurable_const
    simp only [nsq_wOf]; fun_prop
  rw [hsplit, (splitL_preserving m s).measure_preimage
    (hFm.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod, measure_univ, mul_one]
  exact w_tail m hs hl

end TopProb

end TopTails

section TopAssembly


section TopFinal

variable (m : ℕ)

/-- Bad event for the minor given the first column. -/
def Gset : Set (First (m + 1) × Noise (m + 1)) :=
  {p | 9 / 10 ≤ nsq (wOf p.1) ∧ (1 / 100 ≤ |qf (gueMat (m + 1) p.2) (uOf (wOf p.1))| ∨
    nsq (vOf (gueMat (m + 1) p.2) (uOf (wOf p.1))) < 9 / 10)}

private theorem wm__gh_jkivilin_536f7510_56 : True := trivial

theorem measurable_wOf {k : ℕ} : Measurable (fun f : First k => wOf f) := by
  unfold wOf
  refine measurable_pi_iff.2 (fun j => ?_)
  have h1 : Measurable (fun f : First k => (f.2 j).1) := by fun_prop
  have h2 : Measurable (fun f : First k => -(f.2 j).2) := by fun_prop
  exact measurable_mk2.comp (h1.prodMk h2)

theorem measurable_qf_comp {α : Type} [MeasurableSpace α] {k : ℕ}
    {A : α → Matrix (Fin k) (Fin k) ℂ} {x : α → Fin k → ℂ}
    (hA : ∀ i j, Measurable fun a => A a i j) (hx : ∀ i, Measurable fun a => x a i) :
    Measurable fun a => qf (A a) (x a) := by
  unfold qf dotProduct mulVec dotProduct
  refine Complex.measurable_re.comp (Finset.measurable_sum _ (fun i _ => ?_))
  refine (Complex.continuous_conj.measurable.comp (hx i)).mul ?_
  exact Finset.measurable_sum _ (fun j _ => (hA i j).mul (hx j))

theorem measurable_mulVec_comp {α : Type} [MeasurableSpace α] {k : ℕ}
    {A : α → Matrix (Fin k) (Fin k) ℂ} {x : α → Fin k → ℂ}
    (hA : ∀ i j, Measurable fun a => A a i j) (hx : ∀ i, Measurable fun a => x a i) :
    Measurable fun a => A a *ᵥ x a := by
  refine measurable_pi_iff.2 (fun i => ?_)
  unfold mulVec dotProduct
  exact Finset.measurable_sum _ (fun j _ => (hA i j).mul (hx j))

theorem measurable_uOf {k : ℕ} : Measurable (fun x : Fin k → ℂ => uOf x) := by
  unfold uOf
  have : Measurable (fun x : Fin k → ℂ => ((((Real.sqrt (nsq x))⁻¹ : ℝ)) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp measurable_nsq).inv
  exact this.smul measurable_id

theorem measurableSet_Gset : MeasurableSet (Gset m) := by
  have hu : Measurable (fun p : First (m + 1) × Noise (m + 1) => uOf (wOf p.1)) :=
    measurable_uOf.comp (measurable_wOf.comp measurable_fst)
  have hui : ∀ i, Measurable (fun p : First (m + 1) × Noise (m + 1) => uOf (wOf p.1) i) :=
    fun i => (measurable_pi_apply i).comp hu
  have hMij : ∀ i j, Measurable (fun p : First (m + 1) × Noise (m + 1) => gueMat (m + 1) p.2 i j) :=
    fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_gueMat (m + 1)).comp measurable_snd))
  have hq : Measurable (fun p : First (m + 1) × Noise (m + 1) =>
      qf (gueMat (m + 1) p.2) (uOf (wOf p.1))) := measurable_qf_comp hMij hui
  have hv : Measurable (fun p : First (m + 1) × Noise (m + 1) =>
      nsq (vOf (gueMat (m + 1) p.2) (uOf (wOf p.1)))) := by
    refine measurable_nsq.comp ?_
    unfold vOf
    exact (measurable_mulVec_comp hMij hui).sub
      ((Complex.continuous_ofReal.measurable.comp hq).smul hu)
  have hw : Measurable (fun p : First (m + 1) × Noise (m + 1) => nsq (wOf p.1)) :=
    measurable_nsq.comp (measurable_wOf.comp measurable_fst)
  exact (measurableSet_le measurable_const hw).inter
    ((measurableSet_le measurable_const hq.abs).union (measurableSet_lt hv measurable_const))

/-- Given the first column, the minor is bad with small probability (Fubini). -/
theorem G_prob {s : ℝ≥0} (hs : 0 < (s : ℝ)) {l : ℝ} (hl : 0 ≤ l) :
    ((firstMeasure (m + 1) s).prod (gueMeasureV (m + 1) s)) (Gset m)
      ≤ ENNReal.ofReal (2 * Real.exp (-((1 / 100) ^ 2 / (2 * s)))
        + Real.exp (l * (9 / 10)) * ((1 + l * s) ^ m)⁻¹) := by
  rw [Measure.prod_apply (measurableSet_Gset m)]
  have hslice : ∀ f : First (m + 1), gueMeasureV (m + 1) s (Prod.mk f ⁻¹' Gset m)
      ≤ ENNReal.ofReal (2 * Real.exp (-((1 / 100) ^ 2 / (2 * s)))
        + Real.exp (l * (9 / 10)) * ((1 + l * s) ^ m)⁻¹) := by
    intro f
    by_cases hf : 9 / 10 ≤ nsq (wOf f)
    · have hu : nsq (uOf (wOf f)) = 1 := nsq_uOf (by linarith)
      have hsub : Prod.mk f ⁻¹' Gset m
          ⊆ {ξ | 1 / 100 ≤ |qf (gueMat (m + 1) ξ) (uOf (wOf f))|}
            ∪ {ξ | nsq (vOf (gueMat (m + 1) ξ) (uOf (wOf f))) < 9 / 10} := by
        intro ξ hξ
        simp only [Gset, Set.mem_preimage, Set.mem_setOf_eq] at hξ
        exact hξ.2
      calc gueMeasureV (m + 1) s (Prod.mk f ⁻¹' Gset m)
          ≤ gueMeasureV (m + 1) s ({ξ | 1 / 100 ≤ |qf (gueMat (m + 1) ξ) (uOf (wOf f))|}
            ∪ {ξ | nsq (vOf (gueMat (m + 1) ξ) (uOf (wOf f))) < 9 / 10}) := measure_mono hsub
        _ ≤ gueMeasureV (m + 1) s {ξ | 1 / 100 ≤ |qf (gueMat (m + 1) ξ) (uOf (wOf f))|}
            + gueMeasureV (m + 1) s {ξ | nsq (vOf (gueMat (m + 1) ξ) (uOf (wOf f))) < 9 / 10} :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * Real.exp (-((1 / 100) ^ 2 / (2 * s))))
            + ENNReal.ofReal (Real.exp (l * (9 / 10)) * ((1 + l * s) ^ m)⁻¹) :=
            add_le_add (qf_tailV (m + 1) hs hu (by norm_num)) (v_tail m hs hu hl)
        _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    · have : Prod.mk f ⁻¹' Gset m = ∅ := by
        ext ξ
        simp only [Gset, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro h; exact absurd h hf
      rw [this, measure_empty]; exact bot_le
  calc ∫⁻ f, gueMeasureV (m + 1) s (Prod.mk f ⁻¹' Gset m) ∂(firstMeasure (m + 1) s)
      ≤ ∫⁻ _, ENNReal.ofReal (2 * Real.exp (-((1 / 100) ^ 2 / (2 * s)))
        + Real.exp (l * (9 / 10)) * ((1 + l * s) ^ m)⁻¹) ∂(firstMeasure (m + 1) s) :=
        lintegral_mono hslice
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]


/-- Failure probability of `λ1 ≥ 1` for the Gaussian matrix of size `b`. -/
def topFail (b : ℕ) : ℝ :=
  normFail b + 4 * Real.exp (-((b : ℝ) / 20000)) + 2 * (Real.exp ((b : ℝ) / 10) * (9 / 10) ^ (b - 2))

theorem topFail_nonneg (b : ℕ) : 0 ≤ topFail b := by
  unfold topFail normFail; positivity

theorem not_top_sub (hb : 2 ≤ m + 2) :
    gueMat (m + 2) ⁻¹' {A | ¬ TopEv (m + 2) hb A}
      ⊆ gueMat (m + 2) ⁻¹' {A | ¬ BndEv (m + 2) A} ∪ (splitL (m + 1)) ⁻¹'
        ({p | 1 / 100 ≤ |p.1.1|} ∪ {p | nsq (wOf p.1) < 9 / 10} ∪ Gset m) := by
  intro ξ hξ
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union] at hξ ⊢
  by_contra hcon
  simp only [not_or, not_not] at hcon
  obtain ⟨⟨hA, h4⟩, ⟨hEa, hEw⟩, hG⟩ := hcon
  apply hξ
  set A := gueMat (m + 2) ξ
  have hwfun : (fun j : Fin (m + 1) => A j.succ 0) = wOf (splitL (m + 1) ξ).1 :=
    funext (fun j => gueMat_s0 (m + 1) ξ j)
  have hsubm : A.submatrix Fin.succ Fin.succ = gueMat (m + 1) (splitL (m + 1) ξ).2 := by
    funext i j; exact gueMat_ss (m + 1) ξ i j
  have ha : (A 0 0).re = (splitL (m + 1) ξ).1.1 := by
    show (gueMat (m + 1 + 1) ξ 0 0).re = _
    rw [gueMat_00]; simp
  have hw : 9 / 10 ≤ nsq (wOf (splitL (m + 1) ξ).1) := not_lt.1 hEw
  simp only [Gset, Set.mem_setOf_eq, not_and, not_or, not_le, not_lt] at hG
  obtain ⟨hα, hv⟩ := hG hw
  obtain ⟨x, hx0, hx⟩ := test3 hA (qf_low_of_bnd hA h4) (by rw [hwfun]; exact hw)
    (by rw [ha]; exact (not_le.1 hEa).le) (by rw [hwfun, hsubm]; exact hα.le)
    (by rw [hwfun, hsubm]; exact hv)
  exact ⟨hA, top_of_test hb hA hx0 hx⟩

/-- **`λ1 ≥ 1` with probability at least `1 - topFail b`** for the Gaussian matrix of Section 5.1
(three-vector test along the first row, unitary invariance of the minor, chi-square tails). -/
theorem top_prob (hb : 2 ≤ m + 2) :
    gueLaw (m + 2) {A | ¬ TopEv (m + 2) hb A} ≤ ENNReal.ofReal (topFail (m + 2)) := by
  set b := m + 2 with hbdef
  set s : ℝ≥0 := (b : ℝ≥0)⁻¹ with hs
  have hbpos : (0 : ℝ) < b := by rw [hbdef]; positivity
  have hs0 : 0 < (s : ℝ) := by rw [hs, NNReal.coe_inv, NNReal.coe_natCast]; positivity
  have hsb : (s : ℝ) = 1 / b := by rw [hs, NNReal.coe_inv, NNReal.coe_natCast, one_div]
  set l : ℝ := b / 9 with hl
  have hl0 : 0 ≤ l := by positivity
  set Ea : Set (First (m + 1) × Noise (m + 1)) := {p | 1 / 100 ≤ |p.1.1|} with hEa
  set Ew : Set (First (m + 1) × Noise (m + 1)) := {p | nsq (wOf p.1) < 9 / 10} with hEw
  have hEam : MeasurableSet Ea :=
    measurableSet_le measurable_const (by fun_prop)
  have hEwm : MeasurableSet Ew :=
    measurableSet_lt (measurable_nsq.comp (measurable_wOf.comp measurable_fst)) measurable_const
  have hXm : MeasurableSet (Ea ∪ Ew ∪ Gset m) := (hEam.union hEwm).union (measurableSet_Gset m)
  set e : ℝ := Real.exp (-((1 / 100) ^ 2 / (2 * s))) with he
  have heb : e = Real.exp (-((b : ℝ) / 20000)) := by
    rw [he, hsb]; congr 1; field_simp; ring
  have hEa_b : ((firstMeasure (m + 1) s).prod (gueMeasureV (m + 1) s)) Ea
      ≤ ENNReal.ofReal (2 * e) := by
    have : Ea = ({x : ℝ | 1 / 100 ≤ |x|} ×ˢ Set.univ) ×ˢ Set.univ := by
      ext p; simp [hEa]
    rw [this, Measure.prod_prod, measure_univ, mul_one, firstMeasure, Measure.prod_prod,
      measure_univ, mul_one, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (gauss_abs_tail hs0 (by norm_num))
  have hEw_b : ((firstMeasure (m + 1) s).prod (gueMeasureV (m + 1) s)) Ew
      ≤ ENNReal.ofReal (Real.exp (l * (9 / 10)) * ((1 + l * s) ^ (m + 1))⁻¹) := by
    have : Ew = {f : First (m + 1) | nsq (wOf f) < 9 / 10} ×ˢ Set.univ := by
      ext p; simp [hEw]
    rw [this, Measure.prod_prod, measure_univ, mul_one]
    exact w_tail (m + 1) hs0 hl0
  have hG_b := G_prob m hs0 hl0
  have hchi : ∀ k : ℕ, Real.exp (l * (9 / 10)) * ((1 + l * s) ^ k)⁻¹
      = Real.exp ((b : ℝ) / 10) * (9 / 10) ^ k := by
    intro k
    rw [hsb, hl]
    have : (1 + (b : ℝ) / 9 * (1 / b)) = 10 / 9 := by field_simp; ring
    rw [this, ← inv_pow]
    congr 1
    · congr 1; ring
    · norm_num
  have hsplit : gueMeasure b ((splitL (m + 1)) ⁻¹' (Ea ∪ Ew ∪ Gset m))
      ≤ ENNReal.ofReal (4 * e + 2 * (Real.exp ((b : ℝ) / 10) * (9 / 10) ^ (b - 2))) := by
    rw [gueMeasure_eq, (splitL_preserving (m + 1) s).measure_preimage hXm.nullMeasurableSet]
    calc ((firstMeasure (m + 1) s).prod (gueMeasureV (m + 1) s)) (Ea ∪ Ew ∪ Gset m)
        ≤ ((firstMeasure (m + 1) s).prod (gueMeasureV (m + 1) s)) Ea
          + ((firstMeasure (m + 1) s).prod (gueMeasureV (m + 1) s)) Ew
          + ((firstMeasure (m + 1) s).prod (gueMeasureV (m + 1) s)) (Gset m) := by
          refine (measure_union_le _ _).trans ?_
          gcongr
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * e)
          + ENNReal.ofReal (Real.exp (l * (9 / 10)) * ((1 + l * s) ^ (m + 1))⁻¹)
          + ENNReal.ofReal (2 * e + Real.exp (l * (9 / 10)) * ((1 + l * s) ^ m)⁻¹) := by
          gcongr
      _ = ENNReal.ofReal (2 * e + Real.exp (l * (9 / 10)) * ((1 + l * s) ^ (m + 1))⁻¹
          + (2 * e + Real.exp (l * (9 / 10)) * ((1 + l * s) ^ m)⁻¹)) := by
          have p1 : 0 ≤ 2 * e := by positivity
          have p2 : 0 ≤ Real.exp (l * (9 / 10)) * ((1 + l * s) ^ (m + 1))⁻¹ := by positivity
          have p3 : 0 ≤ Real.exp (l * (9 / 10)) * ((1 + l * s) ^ m)⁻¹ := by positivity
          rw [ENNReal.ofReal_add (add_nonneg p1 p2) (add_nonneg p1 p3), ENNReal.ofReal_add p1 p2,
            ENNReal.ofReal_add p1 p3]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [hchi, hchi]
          have hbm : b - 2 = m := by omega
          rw [hbm]
          have h1 : ((9 : ℝ) / 10) ^ (m + 1) ≤ (9 / 10) ^ m :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have h2 : 0 ≤ Real.exp ((b : ℝ) / 10) := (Real.exp_pos _).le
          nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  rw [gueLaw_apply]
  calc gueMeasure b (gueMat b ⁻¹' {A | ¬ TopEv b hb A})
      ≤ gueMeasure b (gueMat b ⁻¹' {A | ¬ BndEv b A}
          ∪ (splitL (m + 1)) ⁻¹' (Ea ∪ Ew ∪ Gset m)) := measure_mono (not_top_sub m hb)
    _ ≤ gueMeasure b (gueMat b ⁻¹' {A | ¬ BndEv b A})
          + gueMeasure b ((splitL (m + 1)) ⁻¹' (Ea ∪ Ew ∪ Gset m)) := measure_union_le _ _
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_57
    _ ≤ ENNReal.ofReal (normFail b)
          + ENNReal.ofReal (4 * e + 2 * (Real.exp ((b : ℝ) / 10) * (9 / 10) ^ (b - 2))) := by
        gcongr
        rw [← gueLaw_apply]; exact bnd_prob b (by omega)
    _ = ENNReal.ofReal (topFail b) := by
        rw [← ENNReal.ofReal_add (by unfold normFail; positivity) (by positivity), topFail, heb]
        ring_nf

/-- **HypTop holds**: `P(λ1 < 1) ≤ topFail b`. -/
theorem hypTop_holds (b : ℕ) (hb : 2 ≤ b) : HypTop b hb (topFail b) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
  exact top_prob m hb

/-- **HypNorm holds**: `P(not (λ1 ≥ 1 and ‖A‖op ≤ 4)) ≤ topFail b + normFail b`. -/
theorem hypNorm_holds (b : ℕ) (hb : 2 ≤ b) : HypNorm b hb (topFail b + normFail b) :=
  hypNorm_of_top b hb (hypTop_holds b hb) (topFail_nonneg b)

end TopFinal

section ChainF2

/-- **Main theorem with HypNorm discharged.** As `gb_chain_F`, with the operator-norm and
top-eigenvalue statements of (5.2) proved (failure probability `topFail b + normFail b`); the
remaining hypotheses are HypGap and HypHaar. -/
theorem gb_chain_F2 (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (b : ℕ) (hb : 2 ≤ b) (L : ℕ)
    {gap mu eps0 β h0 t0 δG δF r1 r2 t1 t3 : ℝ} {K : ℕ}
    (hGap : HypGap b hb gap δG) (hHaar : HypHaar b hb)
    (hDN : DelocNum b L mu eps0 K r1 r2 t1 t3) (hN : GbNum b q L gap mu eps0 K β h0 t0 δF)
    (hδG : 0 ≤ δG)
    (hδ : topFail b + normFail b + δG + delocBound b r2 t1 t3 + δF ≤ 1 / 2)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (chg : Fin b × Fin b → ZMod q) {Fr : Type}
    (R : SP363.Refutation p (SP362.tseitin (Gb b) q (SP362B.toO (lexOrient b)) chg) Fr)
    (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    L < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d :=
  gb_chain_F q hq2 hq3 b hb L (hypNorm_holds b hb) hGap hHaar hDN hN
    (add_nonneg (topFail_nonneg b) (by unfold normFail; positivity)) hδG hδ p hpq chg R d hd hdepth

end ChainF2

end TopAssembly

end SP364

#print axioms SP364.lemma0_rc
#print axioms SP364.lemma0_count_rc
#print axioms SP364.aligned_close_rc
#print axioms SP364.theoremB_core_rc
#print axioms SP364.wAdj_herm
#print axioms SP364.wAdj_gauge
#print axioms SP364.isMaximiser_gaugeW
#print axioms SP364.WselW_max
#print axioms SP364.wDecoder_label
#print axioms SP364.wDecoder_equivariant
#print axioms SP364.theoremW_det
#print axioms SP364.prob_bound_ev
#print axioms SP364.theoremW_exact
#print axioms SP364.Gb_connected
#print axioms SP364.Gb_degree
#print axioms SP364.Gb_edges
#print axioms SP364.tPot_gauge
#print axioms SP364.hQ_gauge
#print axioms SP364.hOf_cob
#print axioms SP364.tOf_cob
#print axioms SP364.hOf_pert
#print axioms SP364.hOf_surj
#print axioms SP364.hOf_fibres
#print axioms SP364.gbDecoder_equivariant
#print axioms SP364.gb_good_of_W
#print axioms SP364.card_EPert_Gb
#print axioms SP364.gb_prob
#print axioms SP364.rot2_preserving
#print axioms SP364.measurable_gueMat
#print axioms SP364.gueMat_herm
#print axioms SP364.rotN_preserving
#print axioms SP364.wAdj_gueMat
#print axioms SP364.wAdj_law
#print axioms SP364.cover_count
#print axioms SP364.gb_half
#print axioms SP364.gb_chain
#print axioms SP364.qf_eigen
#print axioms SP364.eig_parseval
#print axioms SP364.specEv_of_eig
#print axioms SP364.pairs_preserving
#print axioms SP364.coord_tail
#print axioms SP364.count_small
#print axioms SP364.max_tail
#print axioms SP364.deloc_prob
#print axioms SP364.measurableSet_delocM
#print axioms SP364.hypGUE_of
#print axioms SP364.gb_chain_F
#print axioms SP364.gue_linear_law
#print axioms SP364.gueVar_qfL
#print axioms SP364.qf_tail
#print axioms SP364.sep_card_le
#print axioms SP364.exists_net
#print axioms SP364.eig_bound_of_net
#print axioms SP364.bnd_prob
#print axioms SP364.hypNorm_of_top
#print axioms SP364.gue_linear_lawV
#print axioms SP364.gueVarV_ellH
#print axioms SP364.ellH_HL
#print axioms SP364.conjL_preserving
#print axioms SP364.splitL_preserving
#print axioms SP364.chi_lower
#print axioms SP364.test3
#print axioms SP364.top_of_test
#print axioms SP364.gueLaw_apply
#print axioms SP364.qf_tailV
#print axioms SP364.exists_unitary_col
#print axioms SP364.vOf_conj
#print axioms SP364.w_tail
#print axioms SP364.v_tail
#print axioms SP364.G_prob
#print axioms SP364.top_prob
#print axioms SP364.hypTop_holds
#print axioms SP364.hypNorm_holds
#print axioms SP364.gb_chain_F2

-- ===== END OF VERBATIM COPY OF 364 GUEChain.lean (sha256 1c207d911d05f2570d26214d551d5a156770747f95c2605b7e4fca6720850df2). Everything below is SP365. =====

/-! # SP365 parts H, G and N: HypHaar and HypGap discharged, numeric conditions of 364 proved for the family `y = b^(1/80)`, and the final unconditional bound `tseitin_Gb_lower` for `b ≥ 10^160` -/

-- ----- S1 -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

private theorem wm__gh_jkivilin_536f7510_57 : True := trivial

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section Spec

variable {n : ℕ}

theorem eigvec_dot {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (i j : Fin n) :
    star ⇑(hA.eigenvectorBasis j) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = if j = i then 1 else 0 := by
  rw [← eig_coord hA, WithLp.toLp_ofLp, OrthonormalBasis.inner_eq_ite]

theorem eig_sorted {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {k k' : Fin (Fintype.card (Fin n))}
    (h : k ≤ k') : hA.eigenvalues₀ k' ≤ hA.eigenvalues₀ k := hA.eigenvalues₀_antitone h

/-- Coefficients of a combination of eigenvectors. -/
theorem eig_coef_comb {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {m : ℕ}
    (e : Fin m → Fin n) (he : Function.Injective e) (c : Fin m → ℂ) (j : Fin n) :
    star ⇑(hA.eigenvectorBasis j) ⬝ᵥ (∑ i, c i • ⇑(hA.eigenvectorBasis (e i)))
      = if h : ∃ i, e i = j then c (Classical.choose h) else 0 := by
  classical
  rw [dotProduct_sum]
  simp_rw [dotProduct_smul, eigvec_dot, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (Classical.choose h)]
    · rw [if_pos (Classical.choose_spec h).symm]
    · intro i _ hi
      rw [if_neg]
      intro hji
      apply hi
      apply he
      rw [← hji, Classical.choose_spec h]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro hji
    exact h ⟨i, hji.symm⟩

/-- **Weyl's inequality** for every ordered eigenvalue. -/
theorem weyl_le {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ}
    (hAB : ∀ x : Fin n → ℂ, qf A x ≤ qf B x + δ * nsq x) (k : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k + δ := by
  classical
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  set K := k.val with hK
  have hKn : K < Fintype.card (Fin n) := k.isLt
  -- indices `0..K` for `A` and `0..K-1` for `B`
  let iA : Fin (K + 1) → Fin (Fintype.card (Fin n)) := fun i => ⟨i.val, by omega⟩
  let iB : Fin K → Fin (Fintype.card (Fin n)) := fun j => ⟨j.val, by omega⟩
  let eA : Fin (K + 1) → Fin n := fun i => eEnum n (iA i)
  let eB : Fin K → Fin n := fun j => eEnum n (iB j)
  have heA : Function.Injective eA := by
    intro i i' h
    have := (eEnum n).injective h
    simp only [iA, Fin.mk.injEq] at this
    exact Fin.ext this
  let a : Fin (K + 1) → (Fin n → ℂ) := fun i => ⇑(hA.eigenvectorBasis (eA i))
  let f : (Fin (K + 1) → ℂ) →ₗ[ℂ] (Fin K → ℂ) :=
    { toFun := fun c j => star ⇑(hB.eigenvectorBasis (eB j)) ⬝ᵥ (∑ i, c i • a i)
      map_add' := by
        intro c d; funext j
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, dotProduct_add]
      map_smul' := by
        intro r c; funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum,
          dotProduct_smul] }
  have hker : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hc
  set x : Fin n → ℂ := ∑ i, c i • a i with hx
  -- coefficients of `x` in the eigenbasis of `A`
  have hcoefA := eig_coef_comb hA eA heA c
  -- Parseval for `x`
  have hnsq : nsq x = ∑ i, ‖c i‖ ^ 2 := by
    rw [← eig_parseval hA x]
    simp_rw [hx, a, hcoefA]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image eA))]
    · rw [Finset.sum_image (fun i _ i' _ h => heA h)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h : ∃ i', eA i' = eA i := ⟨i, rfl⟩
      rw [dif_pos h, heA (Classical.choose_spec h)]
    · intro j _ hj
      rw [dif_neg]
      · simp
      · rintro ⟨i, hi⟩; exact hj (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have hpos : 0 < nsq x := by
    rw [hnsq]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h; push_neg at h; exact hc0 (funext h)
    calc (0 : ℝ) < ‖c i‖ ^ 2 := by positivity
      _ ≤ ∑ i, ‖c i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖c i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  -- lower bound for `qf A x`
  have hA_low : hA.eigenvalues₀ k * nsq x ≤ qf A x := by
    rw [qf_eigen hA x, hnsq]
    simp_rw [hx, a, hcoefA]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image eA))]
    · rw [Finset.sum_image (fun i _ i' _ h => heA h), Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h : ∃ i', eA i' = eA i := ⟨i, rfl⟩
      rw [dif_pos h, heA (Classical.choose_spec h)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [eigenvalues_eEnum]
      apply eig_sorted
      show iA i ≤ k
      rw [Fin.le_def]; simp only [iA]; omega
    · intro j _ hj
      rw [dif_neg]
      · simp
      · rintro ⟨i, hi⟩; exact hj (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  -- upper bound for `qf B x`
  have hB_up : qf B x ≤ hB.eigenvalues₀ k * nsq x := by
    rw [qf_eigen hB x, ← eig_parseval hB x, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hj : ((eEnum n).symm j).val < K
    · have : star ⇑(hB.eigenvectorBasis j) ⬝ᵥ x = 0 := by
        have h1 := congrFun hc ⟨((eEnum n).symm j).val, hj⟩
        have h2 : eB ⟨((eEnum n).symm j).val, hj⟩ = j := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_58
          simp only [eB, iB]
          rw [show (⟨((eEnum n).symm j).val, _⟩ : Fin (Fintype.card (Fin n))) = (eEnum n).symm j
            from Fin.ext rfl, Equiv.apply_symm_apply]
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
        rw [h2] at h1
        exact h1
      rw [this]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : hB.eigenvalues j = hB.eigenvalues₀ ((eEnum n).symm j) := by
        rw [← eigenvalues_eEnum, Equiv.apply_symm_apply]
      rw [this]
      apply eig_sorted
      rw [Fin.le_def]; omega
  have := hAB x
  have h3 : hA.eigenvalues₀ k * nsq x ≤ (hB.eigenvalues₀ k + δ) * nsq x := by nlinarith
  exact le_of_mul_le_mul_right h3 hpos


private theorem wm__gh_jkivilin_536f7510_58 : True := trivial

theorem unit_conj_charpoly {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : (U * A * Uᴴ).charpoly = A.charpoly := by
  obtain ⟨h1, h2⟩ := unitary_conj_mul n hU
  let M : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨U, Uᴴ, h2, h1⟩
  have hM : (↑M : Matrix (Fin n) (Fin n) ℂ)⁻¹ = Uᴴ := by rw [← Matrix.coe_units_inv]; rfl
  have := Matrix.charpoly_units_conj M A
  rwa [hM] at this

theorem herm_conj {U : Matrix (Fin n) (Fin n) ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : (U * A * Uᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA.eq, Matrix.mul_assoc]

/-- Eigenvalues are invariant under unitary conjugation. -/
theorem eigenvalues₀_conj {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : (U * A * Uᴴ).IsHermitian) :
    hB.eigenvalues₀ = hA.eigenvalues₀ := by
  have h := (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hB hA).2 (unit_conj_charpoly hU A)
  funext k
  rw [← eigenvalues_eEnum hB, ← eigenvalues_eEnum hA, h]

/-- The `k`-th largest eigenvalue as a function on all matrices (`0` off the Hermitian ones). -/
def ev (n : ℕ) (k : Fin (Fintype.card (Fin n))) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  if h : M.IsHermitian then h.eigenvalues₀ k else 0

theorem ev_of_herm {M : Matrix (Fin n) (Fin n) ℂ} (h : M.IsHermitian) (k : Fin (Fintype.card (Fin n))) :
    ev n k M = h.eigenvalues₀ k := by
  unfold ev; rw [dif_pos h]

theorem ev_conj {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin (Fintype.card (Fin n))) :
    ev n k (U * M * Uᴴ) = ev n k M := by
  obtain ⟨h1, h2⟩ := unitary_conj_mul n hU
  by_cases hM : M.IsHermitian
  · rw [ev_of_herm (herm_conj hM), ev_of_herm hM, eigenvalues₀_conj hU hM]
  · have hM' : ¬ (U * M * Uᴴ).IsHermitian := by
      intro h
      apply hM
      have h3 : M = Uᴴ * (U * M * Uᴴ) * Uᴴᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
        simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
        rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      rw [h3]; exact herm_conj h
    unfold ev; rw [dif_neg hM, dif_neg hM']

/-- `|x* M x| ≤ sqrt(frob M) |x|²`. -/
theorem abs_qf_le_frob (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    |qf M x| ≤ Real.sqrt (frob n M) * nsq x := by
  have h1 : |qf M x| ≤ ∑ i, ∑ j, ‖M i j‖ * (‖x i‖ * ‖x j‖) := by
    unfold qf
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [dot_mulVec_expand]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun j _ => le_of_eq ?_))))
    rw [norm_mul, norm_mul, Complex.norm_conj]; ring
  have h2 : ∑ i, ∑ j, ‖M i j‖ * (‖x i‖ * ‖x j‖)
      ≤ Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, (‖x i‖ * ‖x j‖) ^ 2) := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun p : Fin n × Fin n => ‖M p.1 p.2‖)
      (fun p => ‖x p.1‖ * ‖x p.2‖)
  have h3 : ∑ i, ∑ j, (‖x i‖ * ‖x j‖) ^ 2 = nsq x ^ 2 := by
    unfold nsq
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have h4 : Real.sqrt (nsq x ^ 2) = nsq x := Real.sqrt_sq (by unfold nsq; positivity)
  rw [h3, h4] at h2
  unfold frob
  linarith

theorem qf_sub (A B : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    qf A x = qf B x + qf (A - B) x := by
  unfold qf
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]; ring

/-- Weyl's inequality with the Frobenius bound. -/
theorem ev_lip {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card (Fin n))) : |ev n k A - ev n k B| ≤ Real.sqrt (frob n (A - B)) := by
  rw [ev_of_herm hA, ev_of_herm hB, abs_le]
  have hfr : ∀ M : Matrix (Fin n) (Fin n) ℂ, frob n (-M) = frob n M := by
    intro M; unfold frob; simp
  constructor
  · have := weyl_le hB hA (δ := Real.sqrt (frob n (A - B))) (fun x => by
      rw [qf_sub B A x]
      have := abs_qf_le_frob (B - A) x
      have hf : frob n (B - A) = frob n (A - B) := by rw [show B - A = -(A - B) by abel, hfr]
      rw [hf] at this
      linarith [(abs_le.1 this).2]) k
    linarith
  · have := weyl_le hA hB (δ := Real.sqrt (frob n (A - B))) (fun x => by
      rw [qf_sub A B x]
      have := abs_qf_le_frob (A - B) x
      linarith [(abs_le.1 this).2]) k
    linarith

theorem continuous_frob : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => frob n M) := by
  unfold frob; fun_prop

theorem frob_zero : frob n (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by unfold frob; simp

theorem continuousOn_ev (k : Fin (Fintype.card (Fin n))) :
    ContinuousOn (ev n k) {M : Matrix (Fin n) (Fin n) ℂ | M.IsHermitian} := by
  intro A hA
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Filter.Tendsto (fun M : Matrix (Fin n) (Fin n) ℂ => Real.sqrt (frob n (M - A)))
      (nhdsWithin A {M | M.IsHermitian}) (nhds 0) := by
    have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => Real.sqrt (frob n (M - A))) :=
      (continuous_frob.comp (continuous_id.sub continuous_const)).sqrt
    have := hc.tendsto A
    simp only [sub_self, frob_zero, Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hg
  filter_upwards [self_mem_nhdsWithin] with M hM
  rw [Real.norm_eq_abs]
  exact ev_lip hM hA k

theorem measurable_ev (k : Fin (Fintype.card (Fin n))) : Measurable (ev n k) := by
  classical
  have h : ev n k = {M : Matrix (Fin n) (Fin n) ℂ | M.IsHermitian}.piecewise (ev n k) 0 := by
    funext M
    by_cases hM : M.IsHermitian
    · rw [Set.piecewise_eq_of_mem _ _ _ hM]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hM]; unfold ev; rw [dif_neg hM]; rfl
  rw [h]
  exact ContinuousOn.measurable_piecewise (continuousOn_ev k) continuousOn_const
    (measurableSet_herm n)

/-- The top position. -/
def k0 (hn : 1 ≤ n) : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; omega⟩

theorem qf_le_top (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (x : Fin n → ℂ) :
    qf A x ≤ hA.eigenvalues₀ (k0 hn) * nsq x := by
  rw [qf_eigen hA, ← eig_parseval hA x, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : hA.eigenvalues j = hA.eigenvalues₀ ((eEnum n).symm j) := by
    rw [← eigenvalues_eEnum, Equiv.apply_symm_apply]
  rw [this]
  apply eig_sorted
  rw [Fin.le_def]; simp [k0]

/-- Mathlib's top eigenvector. -/
def vtop (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) : Fin n → ℂ :=
  ⇑(hA.eigenvectorBasis (eEnum n (k0 hn)))

theorem nsq_vtop (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    nsq (vtop hn hA) = 1 := by
  have h := eig_parseval hA (vtop hn hA)
  rw [← h]
  unfold vtop
  simp_rw [eigvec_dot]
  rw [Finset.sum_eq_single (eEnum n (k0 hn))]
  · simp
  · intro j _ hj; rw [if_neg hj]; simp
  · simp

theorem mulVec_vtop (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A *ᵥ vtop hn hA = (hA.eigenvalues₀ (k0 hn) : ℂ) • vtop hn hA := by
  unfold vtop
  rw [hA.mulVec_eigenvectorBasis, eigenvalues_eEnum]
  funext i; simp [Complex.real_smul]

theorem qf_vtop (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    qf A (vtop hn hA) = hA.eigenvalues₀ (k0 hn) := by
  unfold qf
  rw [mulVec_vtop, dotProduct_smul, dot_self_nsq, nsq_vtop]
  simp

/-- Positive homogeneity of the top eigenvalue. -/
theorem ev_top_smul (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) (M : Matrix (Fin n) (Fin n) ℂ) :
    ev n (k0 hn) ((c : ℂ) • M) = c * ev n (k0 hn) M := by
  by_cases hM : M.IsHermitian
  · have hcM : ((c : ℂ) • M).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, hM.eq]; simp
    rw [ev_of_herm hcM, ev_of_herm hM]
    have hq : ∀ x, qf ((c : ℂ) • M) x = c * qf M x := fun x => qf_smul n c M x
    apply le_antisymm
    · have h1 := qf_vtop hn hcM
      rw [hq] at h1
      have h2 := qf_le_top hn hM (vtop hn hcM)
      rw [nsq_vtop, mul_one] at h2
      rw [← h1]; exact mul_le_mul_of_nonneg_left h2 hc
    · have h1 := qf_le_top hn hcM (vtop hn hM)
      rw [nsq_vtop, mul_one, hq, qf_vtop] at h1
      exact h1
  · by_cases hc0 : c = 0
    · subst hc0
      simp only [Complex.ofReal_zero, zero_smul, zero_mul]
      rw [ev_of_herm (Matrix.isHermitian_zero)]
      have h1 := qf_vtop hn (Matrix.isHermitian_zero (n := Fin n) (α := ℂ))
      unfold qf at h1; simp at h1; linarith
    · have hcM : ¬ ((c : ℂ) • M).IsHermitian := by
        intro h; apply hM
        have : M = ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • M) := by
          rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc0]; simp
        rw [this]
        unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_smul, h.eq]; simp
      unfold ev; rw [dif_neg hM, dif_neg hcM]; ring

end Spec

end SP365

-- ----- HA -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section HaarU

variable (n : ℕ)

/-- The unitary group as a type. -/
abbrev UG := ↥(Matrix.unitaryGroup (Fin n) ℂ)

theorem isCompact_unitary : IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hcl : IsClosed (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    isClosed_unitary
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
      (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1)) : Set (Fin n → Fin n → ℂ)) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  refine IsCompact.of_isClosed_subset hK hcl ?_
  intro U hU
  refine fun i _ j _ => ?_
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_59
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary hU i j

private theorem wm__gh_jkivilin_536f7510_59 : True := trivial

instance : CompactSpace (UG n) := isCompact_iff_compactSpace.1 (isCompact_unitary n)

/-- Normalized Haar measure on the unitary group. -/
def haarU : Measure (UG n) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance : IsProbabilityMeasure (haarU n) :=
  ⟨by
    have := Measure.haarMeasure_self (G := UG n)
      (K₀ := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩)
    exact this⟩

instance : (haarU n).IsMulLeftInvariant := by unfold haarU; infer_instance

theorem measurable_UG_val : Measurable (fun U : UG n => (U : Matrix (Fin n) (Fin n) ℂ)) :=
  continuous_subtype_val.measurable

theorem measurable_UG_entry (i j : Fin n) : Measurable (fun U : UG n => (U : Matrix (Fin n) (Fin n) ℂ) i j) := by
  have : Continuous (fun U : UG n => (U : Matrix (Fin n) (Fin n) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact this.measurable

/-- Moduli of the coordinates. -/
def modv (v : Fin n → ℂ) : Fin n → ℝ := fun i => ‖v i‖

theorem continuous_modv : Continuous (modv n) := by
  unfold modv; fun_prop

theorem measurable_star_mulVec (v : Fin n → ℂ) :
    Measurable (fun U : UG n => modv n ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ v)) := by
  apply (continuous_modv n).measurable.comp
  apply measurable_pi_lambda
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact (continuous_star.measurable.comp (measurable_UG_entry n j i)).mul_const _

/-- **The law of `U* v` for Haar `U` does not depend on the unit vector `v`.** -/
theorem haar_kappa (m : ℕ) {v : Fin (m + 1) → ℂ} (hv : nsq v = 1) (S : Set (Fin (m + 1) → ℝ))
    (hS : MeasurableSet S) :
    haarU (m + 1) {U | modv (m + 1) ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *ᵥ v) ∈ S}
      = haarU (m + 1) {U | modv (m + 1) ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ᴴ *ᵥ
          Pi.single (0 : Fin (m + 1)) (1 : ℂ)) ∈ S} := by
  obtain ⟨W, hW, hWv⟩ := exists_unitary_col m hv
  set Wg : UG (m + 1) := ⟨W, hW⟩
  have hset : {U : UG (m + 1) | modv (m + 1) ((U : Matrix _ _ ℂ)ᴴ *ᵥ v) ∈ S}
      = (fun U => Wg⁻¹ * U) ⁻¹' {U | modv (m + 1) ((U : Matrix _ _ ℂ)ᴴ *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℂ)) ∈ S} := by
    ext U
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    have e1 : (Wg⁻¹ * U : UG (m + 1)).1 = Wᴴ * U.1 := by
      rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val]; rfl
    have : ((Wg⁻¹ * U : UG (m + 1)).1)ᴴ *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℂ)
        = (U.1)ᴴ *ᵥ v := by
      rw [e1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec,
        hWv]
    rw [this]
  have hmeas : MeasurableSet {U : UG (m + 1) | modv (m + 1) ((U : Matrix _ _ ℂ)ᴴ *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℂ)) ∈ S} :=
    (measurable_star_mulVec (m + 1) _) hS
  rw [hset, ← Measure.map_apply (measurable_const_mul _) hmeas, MeasureTheory.map_mul_left_eq_self]

end HaarU

section GUEConj

variable (b : ℕ)

/-- **The Gaussian matrix law is invariant under `A ↦ U* A U`.** -/
theorem gueLaw_conj {U : Matrix (Fin b) (Fin b) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin b) ℂ) :
    (gueLaw b).map (fun A => Uᴴ * A * U) = gueLaw b := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup (Fin b) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (unitary_conj_mul b hU).1
  have hm : Measurable (fun A : Matrix (Fin b) (Fin b) ℂ => Uᴴ * A * U) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply]
    fun_prop
  unfold gueLaw
  rw [Measure.map_map hm (measurable_gueMat b)]
  have hfun : (fun A => Uᴴ * A * U) ∘ gueMat b = gueMat b ∘ conjL b Uᴴ := by
    funext ξ
    simp only [Function.comp_apply]
    rw [gueMat_conjL, Matrix.conjTranspose_conjTranspose]
  rw [hfun, ← Measure.map_map (measurable_gueMat b) (conjL b Uᴴ).continuous.measurable,
    gueMeasure_eq, (conjL_preserving b ((b : ℝ≥0)⁻¹) hU').map_eq]

theorem gueLaw_herm_ae : ∀ᵐ A ∂(gueLaw b), A.IsHermitian := by
  rw [ae_iff, gueLaw_apply]
  have : gueMat b ⁻¹' {A | ¬ A.IsHermitian} = ∅ := by
    ext ξ; simp [gueMat_herm b ξ]
  rw [this, measure_empty]

end GUEConj


section GaussVec

variable (n : ℕ)

/-- The real-linear map `x ↦ α(x)` as a continuous linear map. -/
def alphaL : (Fin n ⊕ Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => alphaOf x
      map_add' := fun x y => by funext i; apply Complex.ext <;> simp [alphaOf]
      map_smul' := fun c x => by funext i; apply Complex.ext <;> simp [alphaOf] }

theorem alphaL_apply (x : Fin n ⊕ Fin n → ℝ) : alphaL n x = alphaOf x := rfl

/-- `z ↦ M z` as a continuous real-linear map. -/
def mulVecL (M : Matrix (Fin n) (Fin n) ℂ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => M *ᵥ z
      map_add' := fun x y => Matrix.mulVec_add M x y
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← Matrix.mulVec_smul] }

theorem mulVecL_apply (M : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) : mulVecL n M z = M *ᵥ z := rfl

/-- The law of the standard complex Gaussian vector `α` on `ℂ^n`. -/
def gaussC : Measure (Fin n → ℂ) := (gaussMeasure (Fin n)).map (alphaL n)

instance : IsProbabilityMeasure (gaussC n) := by
  unfold gaussC; infer_instance

/-- Every real functional on `ℂ^n` is `z ↦ Re (c* z)`. -/
def cOf (L : StrongDual ℝ (Fin n → ℂ)) : Fin n → ℂ :=
  fun i => ⟨L (Pi.single i 1), L (Pi.single i Complex.I)⟩

theorem dual_repr (L : StrongDual ℝ (Fin n → ℂ)) (z : Fin n → ℂ) :
    L z = (star (cOf n L) ⬝ᵥ z).re := by
  have hz : z = ∑ i, ((z i).re • (Pi.single i (1 : ℂ) : Fin n → ℂ)
      + (z i).im • (Pi.single i Complex.I : Fin n → ℂ)) := by
    funext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp only [if_pos rfl]
      apply Complex.ext <;> simp
    · intro i _ hij; simp [hij.symm]
    · simp
  conv_lhs => rw [hz]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  unfold dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [cOf, Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem alphaOf_single_inl (i : Fin n) :
    alphaOf (Pi.single (Sum.inl i) (1 : ℝ) : Fin n ⊕ Fin n → ℝ) = Pi.single i 1 := by
  funext j
  simp only [alphaOf, Pi.single_apply, Sum.inl.injEq, reduceCtorEq, if_false]
  by_cases h : j = i
  · subst h; apply Complex.ext <;> simp
  · apply Complex.ext <;> simp [h]

theorem alphaOf_single_inr (i : Fin n) :
    alphaOf (Pi.single (Sum.inr i) (1 : ℝ) : Fin n ⊕ Fin n → ℝ) = Pi.single i Complex.I := by
  funext j
  simp only [alphaOf, Pi.single_apply, Sum.inr.injEq, reduceCtorEq, if_false]
  by_cases h : j = i
  · subst h; apply Complex.ext <;> simp
  · apply Complex.ext <;> simp [h]

theorem charFunDual_gaussC (L : StrongDual ℝ (Fin n → ℂ)) :
    charFunDual (gaussC n) L = Complex.exp (-(nsq (cOf n L) / 4 : ℝ)) := by
  unfold gaussC gaussMeasure
  rw [charFunDual_map, charFunDual_pi]
  simp_rw [charFunDual_real, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, alphaL_apply]
  rw [Fintype.sum_sum_type]
  simp only [alphaOf_single_inl, alphaOf_single_inr]
  unfold nsq
  have hc : ∀ i, ((‖cOf n L i‖ : ℝ) : ℂ) ^ 2
      = ((L (Pi.single i 1) : ℝ) : ℂ) ^ 2 + ((L (Pi.single i Complex.I) : ℝ) : ℂ) ^ 2 := by
    intro i
    have hr : ‖cOf n L i‖ ^ 2 = L (Pi.single i 1) ^ 2 + L (Pi.single i Complex.I) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [cOf]; ring
    rw [← Complex.ofReal_pow, hr]; push_cast; ring
  push_cast
  rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hc]
  ring

/-- **Unitary invariance of the standard complex Gaussian vector.** -/
theorem gaussC_unitary {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (gaussC n).map (fun z => U *ᵥ z) = gaussC n := by
  have hm : (fun z : Fin n → ℂ => U *ᵥ z) = mulVecL n U := rfl
  rw [hm]
  have : IsProbabilityMeasure ((gaussC n).map (mulVecL n U)) := by infer_instance
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_gaussC, charFunDual_gaussC]
  -- the coefficient vector of `L ∘ U` is `Uᴴ c`
  have hc : cOf n (L.comp (mulVecL n U)) = Uᴴ *ᵥ cOf n L := by
    funext i
    have key : ∀ w : Fin n → ℂ, L (U *ᵥ w) = (star (Uᴴ *ᵥ cOf n L) ⬝ᵥ w).re := by
      intro w
      rw [dual_repr n L, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose]
    apply Complex.ext
    · show L (U *ᵥ Pi.single i 1) = _
      rw [key]; simp [dotProduct, Pi.single_apply]
    · show L (U *ᵥ Pi.single i Complex.I) = _
      rw [key]; simp [dotProduct, Pi.single_apply]
  rw [hc, nsq_unitary n (unitary_conj_mul n hU).2]

end GaussVec

section Avg

variable {X : Type} [MeasurableSpace X]

/-- **Averaging over the unitary group.** If for every `U` the law of `g` equals the law of
`F(U, ·)`, and for a.e. `x` the Haar measure of `{U | F(U, x) ∈ S}` is `K`, then the law of `g`
gives `S` the mass `K`. -/
theorem avg_haar (n : ℕ) (μ : Measure X) [IsProbabilityMeasure μ] {F : UG n × X → (Fin n → ℝ)}
    (hF : Measurable F) {g : X → (Fin n → ℝ)} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hlaw : ∀ U, μ (g ⁻¹' S) = μ {x | F (U, x) ∈ S}) {K : ℝ≥0∞}
    (hK : ∀ᵐ x ∂μ, haarU n {U | F (U, x) ∈ S} = K) : μ (g ⁻¹' S) = K := by
  have hpre : MeasurableSet (F ⁻¹' S) := hF hS
  have h1 : μ (g ⁻¹' S) = ∫⁻ U, μ {x | F (U, x) ∈ S} ∂(haarU n) := by
    simp_rw [← hlaw]; simp
  rw [h1]
  have h2 : ∫⁻ U, μ {x | F (U, x) ∈ S} ∂(haarU n) = (haarU n).prod μ (F ⁻¹' S) := by
    rw [Measure.prod_apply hpre]; rfl
  rw [h2, Measure.prod_apply_symm hpre]
  have h3 : ∫⁻ x, haarU n ((fun U => (U, x)) ⁻¹' (F ⁻¹' S)) ∂μ = ∫⁻ x, K ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hK] with x hx
    exact hx
  rw [h3]; simp

end Avg

end SP365

-- ----- HB -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_60
namespace SP365
open SP360C SP360P SP361 SP364

section Power

variable {n : ℕ}

private theorem wm__gh_jkivilin_536f7510_60 : True := trivial

theorem vecMulVec_mulVec' (u v w : Fin n → ℂ) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem eig_mulVec_pow {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : ℝ) (j : Fin n) (k : ℕ) :
    (A + (c : ℂ) • 1) ^ k *ᵥ ⇑(hA.eigenvectorBasis j)
      = (((hA.eigenvalues j + c) ^ k : ℝ) : ℂ) • ⇑(hA.eigenvectorBasis j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, hA.mulVec_eigenvectorBasis,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, ih,
      Matrix.mulVec_smul, ih]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring

/-- Spectral expansion of `(A + c)^k`. -/
theorem herm_pow_expand {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : ℝ) (k : ℕ) :
    (A + (c : ℂ) • 1) ^ k = ∑ j, (((hA.eigenvalues j + c) ^ k : ℝ) : ℂ) •
      vecMulVec ⇑(hA.eigenvectorBasis j) (star ⇑(hA.eigenvectorBasis j)) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  conv_lhs => rw [eig_expand hA (Pi.single i 1)]
  rw [Matrix.mulVec_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mulVec_smul, eig_mulVec_pow, Matrix.smul_mulVec, vecMulVec_mulVec', smul_smul,
    smul_smul, mul_comm]

theorem trace_outer (v : Fin n → ℂ) : trace (vecMulVec v (star v)) = ((nsq v : ℝ) : ℂ) := by
  rw [trace_vecMulVec]
  unfold nsq dotProduct
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

theorem nsq_eigvec {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j : Fin n) :
    nsq ⇑(hA.eigenvectorBasis j) = 1 := by
  have h := eig_parseval hA ⇑(hA.eigenvectorBasis j)
  rw [← h]
  simp_rw [eigvec_dot]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; rw [if_neg hi]; simp
  · simp

theorem abs_eig_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j : Fin n) :
    |hA.eigenvalues j| ≤ Real.sqrt (frob n A) := by
  have h1 := abs_qf_le_frob A ⇑(hA.eigenvectorBasis j)
  have h2 : qf A ⇑(hA.eigenvectorBasis j) = hA.eigenvalues j := by
    unfold qf
    rw [hA.mulVec_eigenvectorBasis]
    rw [show (hA.eigenvalues j) • ⇑(hA.eigenvectorBasis j) =
      ((hA.eigenvalues j : ℂ)) • ⇑(hA.eigenvectorBasis j) from by funext i; simp [Complex.real_smul]]
    rw [dotProduct_smul, dot_self_nsq, nsq_eigvec]; simp
  rw [h2, nsq_eigvec, mul_one] at h1
  exact h1

/-- The shift making `A + c` positive definite. -/
def cshift (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := Real.sqrt (frob n A) + 1

def powM (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (A + ((cshift A : ℝ) : ℂ) • 1) ^ k

/-- Power iteration for the top spectral projector. -/
def projK (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (((trace (powM k A)).re⁻¹ : ℝ) : ℂ) • powM k A

theorem measurable_projK (k : ℕ) : Measurable (projK (n := n) k) := by
  have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => cshift A) := by
    unfold cshift; exact (continuous_frob.sqrt).add continuous_const
  have hp : Continuous (powM (n := n) k) := by
    unfold powM
    exact (continuous_id.add ((Complex.continuous_ofReal.comp hc).smul continuous_const)).pow k
  have hf : Measurable (fun A : Matrix (Fin n) (Fin n) ℂ => (((trace (powM k A)).re⁻¹ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      (Complex.continuous_re.comp hp.matrix_trace).measurable.inv
  unfold projK
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hf.mul ((continuous_apply_apply i j).comp hp).measurable

/-- Weights of a power iteration concentrate on the strict maximum. -/
theorem weights_tendsto {r : Fin n → ℝ} {j0 : Fin n} (hr : ∀ j, 0 < r j)
    (hmax : ∀ j, j ≠ j0 → r j < r j0) (j : Fin n) :
    Tendsto (fun k : ℕ => r j ^ k / ∑ l, r l ^ k) atTop (𝓝 (if j = j0 then 1 else 0)) := by
  have hr0 := hr j0
  have hq : ∀ l, Tendsto (fun k : ℕ => (r l / r j0) ^ k) atTop (𝓝 (if l = j0 then 1 else 0)) := by
    intro l
    by_cases hl : l = j0
    · subst hl; simp only [if_true, div_self hr0.ne', one_pow]; exact tendsto_const_nhds
    · rw [if_neg hl]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hr l).le hr0.le)
        ((div_lt_one hr0).2 (hmax l hl))
  have hsum : Tendsto (fun k : ℕ => ∑ l, (r l / r j0) ^ k) atTop (𝓝 1) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) (fun l _ => hq l)
    rwa [Finset.sum_ite_eq' Finset.univ j0 (fun _ => (1 : ℝ)), if_pos (Finset.mem_univ _)] at this
  have heq : (fun k : ℕ => r j ^ k / ∑ l, r l ^ k)
      = fun k : ℕ => (r j / r j0) ^ k / ∑ l, (r l / r j0) ^ k := by
    funext k
    have hk : r j0 ^ k ≠ 0 := pow_ne_zero _ hr0.ne'
    simp only [div_pow]
    rw [← Finset.sum_div, div_div_div_cancel_right₀ hk]
  rw [heq]
  have := (hq j).div hsum one_ne_zero
  rwa [div_one] at this

end Power

section Proj

variable {b : ℕ}

/-- Simple top eigenvalue. -/
def SimpleTop (hb : 2 ≤ b) (A : Matrix (Fin b) (Fin b) ℂ) : Prop :=
  ∃ hA : A.IsHermitian, hA.eigenvalues₀ (kSnd hb) < hA.eigenvalues₀ (kTop hb)

/-- The rank-one projector of Mathlib's top eigenvector (`0` off the Hermitian matrices). -/
def Ptop (hb : 2 ≤ b) (A : Matrix (Fin b) (Fin b) ℂ) : Matrix (Fin b) (Fin b) ℂ :=
  if hA : A.IsHermitian then vecMulVec (topVec hb hA) (star (topVec hb hA)) else 0

theorem projK_expand (hb : 2 ≤ b) {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian) (k : ℕ) :
    projK k A = ∑ j, (((hA.eigenvalues j + cshift A) ^ k / ∑ l, (hA.eigenvalues l + cshift A) ^ k : ℝ) : ℂ)
      • vecMulVec ⇑(hA.eigenvectorBasis j) (star ⇑(hA.eigenvectorBasis j)) := by
  have hp : powM k A = ∑ j, (((hA.eigenvalues j + cshift A) ^ k : ℝ) : ℂ) •
      vecMulVec ⇑(hA.eigenvectorBasis j) (star ⇑(hA.eigenvectorBasis j)) :=
    herm_pow_expand hA (cshift A) k
  have htr : (trace (powM k A)).re = ∑ l, (hA.eigenvalues l + cshift A) ^ k := by
    rw [hp, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [trace_smul, trace_outer, nsq_eigvec, smul_eq_mul, Complex.ofReal_one, mul_one,
      Complex.ofReal_re]
  unfold projK
  rw [htr, hp, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_smul]
  congr 1
  push_cast; ring

theorem projK_tendsto (hb : 2 ≤ b) {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian)
    (hs : hA.eigenvalues₀ (kSnd hb) < hA.eigenvalues₀ (kTop hb)) :
    Tendsto (fun k => projK k A) atTop (𝓝 (Ptop hb A)) := by
  set j0 := eEnum b (kTop hb) with hj0
  set r : Fin b → ℝ := fun j => hA.eigenvalues j + cshift A with hr
  have hpos : ∀ j, 0 < r j := by
    intro j
    have := abs_eig_le hA j
    simp only [hr, cshift]
    linarith [(abs_le.1 this).1]
  have hmax : ∀ j, j ≠ j0 → r j < r j0 := by
    intro j hj
    simp only [hr]
    have h1 := eig_le_snd hb hA j hj
    have h2 : hA.eigenvalues j0 = hA.eigenvalues₀ (kTop hb) := eigenvalues_eEnum hA _
    linarith
  have hlim : Tendsto (fun k => projK k A) atTop
      (𝓝 (∑ j, ((if j = j0 then 1 else 0 : ℝ) : ℂ) •
        vecMulVec ⇑(hA.eigenvectorBasis j) (star ⇑(hA.eigenvectorBasis j)))) := by
    simp_rw [projK_expand hb hA]
    refine tendsto_finsetSum _ (fun j _ => ?_)
    exact ((Complex.continuous_ofReal.tendsto _).comp (weights_tendsto hpos hmax j)).smul_const _
  have hsum : (∑ j, ((if j = j0 then 1 else 0 : ℝ) : ℂ) •
      vecMulVec ⇑(hA.eigenvectorBasis j) (star ⇑(hA.eigenvectorBasis j))) = Ptop hb A := by
    rw [Finset.sum_eq_single j0]
    · unfold Ptop topVec; rw [dif_pos hA, if_pos rfl]; simp [hj0]
    · intro j _ hj; rw [if_neg hj]; simp
    · simp
  rwa [hsum] at hlim

theorem topMod_of_Ptop (hb : 2 ≤ b) {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian) (i : Fin b) :
    topMod hb A i = Real.sqrt ((Ptop hb A i i).re) := by
  unfold topMod Ptop
  rw [dif_pos hA, dif_pos hA]
  simp only [vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

/-- Power-iteration approximation of the moduli. -/
def gk (k : ℕ) (A : Matrix (Fin b) (Fin b) ℂ) : Fin b → ℝ := fun i => Real.sqrt ((projK k A i i).re)

theorem measurable_entry (i j : Fin b) : Measurable (fun M : Matrix (Fin b) (Fin b) ℂ => M i j) := by
  fun_prop

theorem measurable_gk (k : ℕ) : Measurable (gk (b := b) k) := by
  apply Measurable.of_eval
  intro i
  exact (Complex.measurable_re.comp ((measurable_entry i i).comp (measurable_projK k))).sqrt

/-- **H2. The moduli of the top eigenvector are a.e. measurable** (given an a.s. simple top
eigenvalue). -/
theorem aemeasurable_topMod (hb : 2 ≤ b) {μ : Measure (Matrix (Fin b) (Fin b) ℂ)}
    (hS : ∀ᵐ A ∂μ, SimpleTop hb A) : AEMeasurable (topMod hb) μ := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun k => gk k)
    (fun k => (measurable_gk k).aemeasurable) ?_
  filter_upwards [hS] with A hA
  obtain ⟨hH, hs⟩ := hA
  rw [tendsto_pi_nhds]
  intro i
  rw [topMod_of_Ptop hb hH]
  have h := projK_tendsto hb hH hs
  have h2 : Tendsto (fun k => projK k A i i) atTop (𝓝 (Ptop hb A i i)) :=
    ((continuous_id.matrix_elem i i).tendsto _).comp h
  exact ((Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp h2))

theorem aemeasurable_Ptop (hb : 2 ≤ b) {μ : Measure (Matrix (Fin b) (Fin b) ℂ)}
    (hS : ∀ᵐ A ∂μ, SimpleTop hb A) : AEMeasurable (Ptop hb) μ := by
  have h : ∀ i j, AEMeasurable (fun A => Ptop hb A i j) μ := by
    intro i j
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun k A => projK k A i j)
      (fun k => ((measurable_entry i j).comp (measurable_projK k)).aemeasurable) ?_
    filter_upwards [hS] with A hA
    obtain ⟨hH, hs⟩ := hA
    exact ((continuous_id.matrix_elem i j).tendsto _).comp (projK_tendsto hb hH hs)
  exact aemeasurable_pi_iff.2 (fun i => aemeasurable_pi_iff.2 (fun j => h i j))

theorem conj_mul_conj {U : Matrix (Fin b) (Fin b) ℂ} (h2 : U * Uᴴ = 1) (X Y : Matrix (Fin b) (Fin b) ℂ) :
    (Uᴴ * X * U) * (Uᴴ * Y * U) = Uᴴ * (X * Y) * U := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ, h2, Matrix.one_mul]

theorem conj_pow {U : Matrix (Fin b) (Fin b) ℂ} (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1)
    (X : Matrix (Fin b) (Fin b) ℂ) (k : ℕ) : (Uᴴ * X * U) ^ k = Uᴴ * X ^ k * U := by
  induction k with
  | zero => simp [h1]
  | succ k ih => rw [pow_succ, ih, conj_mul_conj h2, ← pow_succ]

theorem projK_conj {U : Matrix (Fin b) (Fin b) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin b) ℂ)
    (A : Matrix (Fin b) (Fin b) ℂ) (k : ℕ) : projK k (Uᴴ * A * U) = Uᴴ * projK k A * U := by
  obtain ⟨h1, h2⟩ := unitary_conj_mul b hU
  have hc : cshift (Uᴴ * A * U) = cshift A := by unfold cshift; rw [frob_conj b hU]
  have hp : powM k (Uᴴ * A * U) = Uᴴ * powM k A * U := by
    unfold powM
    rw [hc, ← conj_pow h1 h2]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  have htr : trace (Uᴴ * powM k A * U) = trace (powM k A) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  unfold projK
  rw [hp, htr, Matrix.mul_smul, Matrix.smul_mul]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_61

private theorem wm__gh_jkivilin_536f7510_61 : True := trivial

theorem simple_conj (hb : 2 ≤ b) {U : Matrix (Fin b) (Fin b) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin b) ℂ)
    {A : Matrix (Fin b) (Fin b) ℂ} (hA : SimpleTop hb A) : SimpleTop hb (Uᴴ * A * U) := by
  obtain ⟨hH, hs⟩ := hA
  have hU' : Uᴴ ∈ Matrix.unitaryGroup (Fin b) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (unitary_conj_mul b hU).1
  have hB : (Uᴴ * A * Uᴴᴴ).IsHermitian := herm_conj hH
  rw [Matrix.conjTranspose_conjTranspose] at hB
  refine ⟨hB, ?_⟩
  have := eigenvalues₀_conj hU' hH (by rw [Matrix.conjTranspose_conjTranspose]; exact hB)
  have e : ∀ k, hB.eigenvalues₀ k = hH.eigenvalues₀ k := by
    intro k
    have h3 := congrFun this k
    convert h3 using 2 <;> simp [Matrix.conjTranspose_conjTranspose]
  rw [e, e]; exact hs

/-- **H3. Equivariance of the top projector** at a simple top eigenvalue. -/
theorem Ptop_conj (hb : 2 ≤ b) {U : Matrix (Fin b) (Fin b) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin b) ℂ)
    {A : Matrix (Fin b) (Fin b) ℂ} (hA : SimpleTop hb A) : Ptop hb (Uᴴ * A * U) = Uᴴ * Ptop hb A * U := by
  obtain ⟨hH, hs⟩ := hA
  obtain ⟨hH', hs'⟩ := simple_conj hb hU ⟨hH, hs⟩
  have l1 := projK_tendsto hb hH' hs'
  have l2 : Tendsto (fun k => projK k (Uᴴ * A * U)) atTop (𝓝 (Uᴴ * Ptop hb A * U)) := by
    simp_rw [projK_conj hU]
    have hc : Continuous (fun X : Matrix (Fin b) (Fin b) ℂ => Uᴴ * X * U) := by fun_prop
    exact (hc.tendsto _).comp (projK_tendsto hb hH hs)
  exact tendsto_nhds_unique l1 l2

end Proj


end SP365

-- ----- HC -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section HaarAssembly

variable {b : ℕ}

theorem conj_outer (U : Matrix (Fin b) (Fin b) ℂ) (v : Fin b → ℂ) :
    Uᴴ * vecMulVec v (star v) * U = vecMulVec (Uᴴ *ᵥ v) (star (Uᴴ *ᵥ v)) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
    star_sum, star_mul', Matrix.conjTranspose_apply, star_star, Finset.sum_mul, Finset.mul_sum]
  first
    | (refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_)); ring)
    | (rw [Finset.sum_comm]
       refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_)); ring)

theorem re_outer_diag (w : Fin b → ℂ) (i : Fin b) :
    Real.sqrt ((vecMulVec w (star w) i i).re) = ‖w i‖ := by
  simp only [vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact Real.sqrt_sq (norm_nonneg _)

/-- `(U, A) ↦` moduli of the diagonal of `U* P(A) U`. -/
def Fg (P : Matrix (Fin b) (Fin b) ℂ → Matrix (Fin b) (Fin b) ℂ)
    (x : UG b × Matrix (Fin b) (Fin b) ℂ) : Fin b → ℝ :=
  fun i => Real.sqrt (((x.1.1)ᴴ * P x.2 * x.1.1) i i).re

theorem measurable_Fg {P : Matrix (Fin b) (Fin b) ℂ → Matrix (Fin b) (Fin b) ℂ} (hP : Measurable P) :
    Measurable (Fg P) := by
  apply Measurable.of_eval
  intro i
  unfold Fg
  refine (Complex.measurable_re.comp ?_).sqrt
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.measurable_sum _ (fun l _ => Measurable.mul ?_ ?_)
  · refine Finset.measurable_sum _ (fun k _ => Measurable.mul ?_ ?_)
    · exact continuous_star.measurable.comp ((measurable_UG_entry b k i).comp measurable_fst)
    · exact ((measurable_entry k l).comp hP).comp measurable_snd
  · exact (measurable_UG_entry b l i).comp measurable_fst

theorem measurable_conjU (U : Matrix (Fin b) (Fin b) ℂ) :
    Measurable (fun A : Matrix (Fin b) (Fin b) ℂ => Uᴴ * A * U) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  fun_prop

theorem nsq_topVec (hb : 2 ≤ b) {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian) :
    nsq (topVec hb hA) = 1 := nsq_eigvec hA _

/-- **The GUE side of H4.** -/
theorem gue_side (m : ℕ) (hb : 2 ≤ m + 1) (hS : ∀ᵐ A ∂(gueLaw (m + 1)), SimpleTop hb A)
    {S : Set (Fin (m + 1) → ℝ)} (hSm : MeasurableSet S) :
    gueLaw (m + 1) (topMod hb ⁻¹' S)
      = haarU (m + 1) {U | modv (m + 1) ((U.1)ᴴ *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℂ)) ∈ S} := by
  set μ := gueLaw (m + 1) with hμ
  obtain ⟨P', hPm, hPe⟩ := aemeasurable_Ptop hb hS
  obtain ⟨g, hgm, hge⟩ := aemeasurable_topMod hb hS
  refine avg_haar (m + 1) μ (measurable_Fg hPm) hSm ?_ ?_
  · intro U
    have e1 : μ (topMod hb ⁻¹' S) = μ (g ⁻¹' S) := by
      apply measure_congr
      filter_upwards [hge] with A hA
      rw [Set.mem_preimage, Set.mem_preimage, hA]
    have e2 : μ (g ⁻¹' S) = μ ((fun A => (U.1)ᴴ * A * U.1) ⁻¹' (g ⁻¹' S)) := by
      rw [← Measure.map_apply (measurable_conjU U.1) (hgm hSm), hμ, gueLaw_conj (m + 1) U.2]
    have h1 : ∀ᵐ A ∂μ, topMod hb ((U.1)ᴴ * A * U.1) = g ((U.1)ᴴ * A * U.1) := by
      have h0 : topMod hb =ᵐ[(gueLaw (m + 1)).map (fun A => (U.1)ᴴ * A * U.1)] g := by
        rw [gueLaw_conj (m + 1) U.2]; exact hge
      exact ae_of_ae_map (measurable_conjU U.1).aemeasurable h0
    have e3 : ∀ᵐ A ∂μ, g ((U.1)ᴴ * A * U.1) = Fg P' (U, A) := by
      filter_upwards [h1, hS, hPe] with A h1A hSA hPA
      rw [← h1A]
      obtain ⟨hH, hs⟩ := hSA
      have hH' : ((U.1)ᴴ * A * U.1).IsHermitian := by
        have := herm_conj (U := (U.1)ᴴ) hH
        rwa [Matrix.conjTranspose_conjTranspose] at this
      funext i
      rw [topMod_of_Ptop hb hH', Ptop_conj hb U.2 ⟨hH, hs⟩, hPA]
      rfl
    rw [e1, e2]
    apply measure_congr
    filter_upwards [e3] with A hA
    rw [Set.mem_preimage, Set.mem_preimage, hA]
  · filter_upwards [hS, hPe] with A hSA hPA
    obtain ⟨hH, _⟩ := hSA
    have hv : P' A = vecMulVec (topVec hb hH) (star (topVec hb hH)) := by
      rw [← hPA]; unfold Ptop; rw [dif_pos hH]
    have hset : {U : UG (m + 1) | Fg P' (U, A) ∈ S}
        = {U | modv (m + 1) ((U.1)ᴴ *ᵥ topVec hb hH) ∈ S} := by
      ext U
      simp only [Set.mem_setOf_eq]
      have : Fg P' (U, A) = modv (m + 1) ((U.1)ᴴ *ᵥ topVec hb hH) := by
        funext i
        unfold Fg modv
        simp only
        rw [hv, conj_outer, re_outer_diag]
      rw [this]
    rw [hset]
    exact haar_kappa m (nsq_topVec hb hH) S hSm

/-- Moduli of `α / |α|`. -/
def nmod (α : Fin b → ℂ) : Fin b → ℝ := fun i => ‖α i‖ / Real.sqrt (nsq α)

theorem measurable_nmod : Measurable (nmod (b := b)) := by
  apply Measurable.of_eval
  intro i
  unfold nmod
  exact ((measurable_pi_apply i).norm).div (measurable_nsq.sqrt)

theorem gaussC_ne_zero (m : ℕ) : ∀ᵐ α ∂(gaussC (m + 1)), α ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  unfold gaussC
  have hsub : (alphaL (m + 1)) ⁻¹' {α : Fin (m + 1) → ℂ | α = 0}
      ⊆ (fun x : Fin (m + 1) ⊕ Fin (m + 1) → ℝ => x (Sum.inl 0)) ⁻¹' {0} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_setOf_eq, alphaL_apply] at hx
    have := congrArg Complex.re (congrFun hx 0)
    simp only [alphaOf, Pi.zero_apply, Complex.zero_re] at this
    exact this
  have hnull : gaussMeasure (Fin (m + 1)) ((fun x : Fin (m + 1) ⊕ Fin (m + 1) → ℝ => x (Sum.inl 0)) ⁻¹' {0}) = 0 := by
    unfold gaussMeasure
    apply Measure.pi_eval_preimage_null
    have : NullSingletonClass (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
      nullSingletonClass_gaussianReal (by norm_num)
    exact measure_singleton 0
  have hmeas : MeasurableSet {α : Fin (m + 1) → ℂ | α = 0} := measurableSet_eq
  rw [Measure.map_apply (alphaL (m + 1)).continuous.measurable hmeas]
  exact measure_mono_null hsub hnull

def Fn (x : UG b × (Fin b → ℂ)) : Fin b → ℝ :=
  fun i => ‖((x.1.1)ᴴ *ᵥ x.2) i‖ / Real.sqrt (nsq x.2)

theorem measurable_Fn : Measurable (Fn (b := b)) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun x : UG b × (Fin b → ℂ) => ((x.1.1)ᴴ *ᵥ x.2) i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    refine Finset.measurable_sum _ (fun k _ => Measurable.mul ?_ ?_)
    · exact continuous_star.measurable.comp ((measurable_UG_entry b k i).comp measurable_fst)
    · exact (measurable_pi_apply k).comp measurable_snd
  exact h.norm.div ((measurable_nsq.comp measurable_snd).sqrt)

/-- **The Gaussian side of H4.** -/
theorem gauss_side (m : ℕ) {S : Set (Fin (m + 1) → ℝ)} (hSm : MeasurableSet S) :
    gaussMeasure (Fin (m + 1)) (normMod (m + 1) ⁻¹' S)
      = haarU (m + 1) {U | modv (m + 1) ((U.1)ᴴ *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℂ)) ∈ S} := by
  have h0 : gaussMeasure (Fin (m + 1)) (normMod (m + 1) ⁻¹' S) = gaussC (m + 1) (nmod ⁻¹' S) := by
    unfold gaussC
    rw [Measure.map_apply (alphaL (m + 1)).continuous.measurable (measurable_nmod hSm)]
    rfl
  rw [h0]
  refine avg_haar (m + 1) (gaussC (m + 1)) measurable_Fn hSm ?_ ?_
  · intro U
    have hU' : (U.1)ᴴ ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact (unitary_conj_mul (m + 1) U.2).1
    conv_lhs => rw [← gaussC_unitary (m + 1) hU']
    rw [Measure.map_apply (show Measurable (fun z : Fin (m + 1) → ℂ => (U.1)ᴴ *ᵥ z) from
      (continuous_const.matrix_mulVec continuous_id).measurable) (measurable_nmod hSm)]
    congr 1
    ext α
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Fn]
    have : nmod ((U.1)ᴴ *ᵥ α) = fun i => ‖((U.1)ᴴ *ᵥ α) i‖ / Real.sqrt (nsq α) := by
      funext i; unfold nmod; rw [nsq_unitary (m + 1) (unitary_conj_mul (m + 1) U.2).2]
    rw [this]
    rfl
  · filter_upwards [gaussC_ne_zero m] with α hα
    have hpos : 0 < nsq α := by
      unfold nsq
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra h; push_neg at h; exact hα (funext h)
      calc (0 : ℝ) < ‖α i‖ ^ 2 := by positivity
        _ ≤ ∑ j, ‖α j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖α j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    set c : ℝ := (Real.sqrt (nsq α))⁻¹ with hc
    have hcpos : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hpos)
    set w : Fin (m + 1) → ℂ := (c : ℂ) • α with hw
    have hw1 : nsq w = 1 := by
      rw [hw, nsq_smul_real, hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hset : {U : UG (m + 1) | Fn (U, α) ∈ S} = {U | modv (m + 1) ((U.1)ᴴ *ᵥ w) ∈ S} := by
      ext U
      simp only [Set.mem_setOf_eq]
      have : Fn (U, α) = modv (m + 1) ((U.1)ᴴ *ᵥ w) := by
        funext i
        unfold modv Fn
        rw [hw, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hcpos.le, hc, div_eq_mul_inv, mul_comm]
      rw [this]
    rw [hset]
    exact haar_kappa m hw1 S hSm

/-- **HypHaar from an a.s. simple top eigenvalue.** -/
theorem hypHaar_of_simple (hb : 2 ≤ b) (hS : ∀ᵐ A ∂(gueLaw b), SimpleTop hb A) : HypHaar b hb := by
  have hT := aemeasurable_topMod hb hS
  refine ⟨hT, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  ext S hSm
  rw [Measure.map_apply_of_aemeasurable hT hSm, Measure.map_apply (measurable_normMod _) hSm,
    gue_side m hb hS hSm, gauss_side m hSm]

end HaarAssembly

end SP365

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_62
-- ----- G7a -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

private theorem wm__gh_jkivilin_536f7510_62 : True := trivial

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section NoiseLaw

variable (n : ℕ)

theorem gueVarV_eq_mul (s : ℝ≥0) (L : StrongDual ℝ (Noise n)) :
    gueVarV n s L = s * gueVarV n 1 L := by
  unfold gueVarV
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun i _ => ?_) <;> push_cast <;> ring

theorem gueVarV_smul (s : ℝ≥0) (c : ℝ) (L : StrongDual ℝ (Noise n)) :
    gueVarV n s (c • L) = c ^ 2 * gueVarV n s L := by
  unfold gueVarV
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun i _ => ?_) <;> ring

/-- Scaling the noise by `c` multiplies the variance by `c²`. -/
theorem gueMeasureV_smul (s t : ℝ≥0) (c : ℝ) (ht : (t : ℝ) = c ^ 2 * s) :
    (gueMeasureV n s).map (fun ξ => c • ξ) = gueMeasureV n t := by
  have hm : (fun ξ : Noise n => c • ξ) = ⇑(c • ContinuousLinearMap.id ℝ (Noise n)) := by
    funext ξ; simp
  rw [hm]
  apply Measure.ext_of_charFunDual
  funext M
  rw [charFunDual_map, charFunDual_gueV, charFunDual_gueV]
  have h1 : M.comp (c • ContinuousLinearMap.id ℝ (Noise n)) = c • M :=
    ContinuousLinearMap.ext (fun ξ => by simp)
  rw [h1, gueVarV_smul, gueVarV_eq_mul n s, gueVarV_eq_mul n t, ht]
  congr 2
  push_cast; ring

/-- `ξ + τ ξ'` for independent copies has the law of variance `(1 + τ²) s`. -/
theorem gueMeasureV_add (s t : ℝ≥0) (τ : ℝ) (ht : (t : ℝ) = (1 + τ ^ 2) * s) :
    ((gueMeasureV n s).prod (gueMeasureV n s)).map (fun p => p.1 + τ • p.2) = gueMeasureV n t := by
  set Φ : (Noise n × Noise n) →L[ℝ] Noise n :=
    ContinuousLinearMap.fst ℝ (Noise n) (Noise n) + τ • ContinuousLinearMap.snd ℝ (Noise n) (Noise n)
    with hΦ
  have hm : (fun p : Noise n × Noise n => p.1 + τ • p.2) = ⇑Φ := by
    funext p; simp [hΦ]
  rw [hm]
  haveI : OpensMeasurableSpace (Noise n × Noise n) := Prod.opensMeasurableSpace
  apply Measure.ext_of_charFunDual
  funext M
  rw [charFunDual_map, charFunDual_prod, charFunDual_gueV, charFunDual_gueV, charFunDual_gueV]
  have h1 : (M.comp Φ).comp (ContinuousLinearMap.inl ℝ (Noise n) (Noise n)) = M :=
    ContinuousLinearMap.ext (fun ξ => by simp [hΦ])
  have h2 : (M.comp Φ).comp (ContinuousLinearMap.inr ℝ (Noise n) (Noise n)) = τ • M :=
    ContinuousLinearMap.ext (fun ξ => by simp [hΦ])
  rw [h1, h2, gueVarV_smul, ← Complex.exp_add, gueVarV_eq_mul n s, gueVarV_eq_mul n t, ht]
  congr 1
  push_cast; ring

/-- Second moment of a linear functional of the noise. -/
theorem lin_sq_integrable (s : ℝ≥0) (L : StrongDual ℝ (Noise n)) :
    Integrable (fun ξ => L ξ ^ 2) (gueMeasureV n s) := by
  have h := gue_linear_lawV n s L
  have hi : Integrable (fun x : ℝ => x ^ 2) ((gueMeasureV n s).map L) := by
    rw [h]
    exact (memLp_id_gaussianReal 2).integrable_sq
  exact (integrable_map_measure (by fun_prop) L.continuous.measurable.aemeasurable).1 hi

theorem lin_sq_integral (s : ℝ≥0) (L : StrongDual ℝ (Noise n)) :
    ∫ ξ, L ξ ^ 2 ∂(gueMeasureV n s) = gueVarV n s L := by
  have h := gue_linear_lawV n s L
  have e := integral_map (μ := gueMeasureV n s) (φ := ⇑L) L.continuous.measurable.aemeasurable
    (f := fun x : ℝ => x ^ 2) (by fun_prop)
  rw [h] at e
  rw [← e]
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := gueVarVN n s L)
  rw [variance_of_integral_eq_zero (X := fun x : ℝ => x) measurable_id.aemeasurable
    integral_id_gaussianReal] at hv
  rw [hv]; rfl

theorem lin_integrable (s : ℝ≥0) (L : StrongDual ℝ (Noise n)) :
    Integrable (fun ξ => L ξ) (gueMeasureV n s) := by
  have h := gue_linear_lawV n s L
  have hi : Integrable (fun x : ℝ => x) ((gueMeasureV n s).map L) := by
    rw [h]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  exact (integrable_map_measure (by fun_prop) L.continuous.measurable.aemeasurable).1 hi

/-- Entries of the matrix are linear in the noise. -/
def reL (i j : Fin n) : StrongDual ℝ (Noise n) := ellH n (Matrix.single j i 1)
def imL (i j : Fin n) : StrongDual ℝ (Noise n) := ellH n (Matrix.single j i (-Complex.I))

theorem reL_apply (i j : Fin n) (ξ : Noise n) : reL n i j ξ = (gueMat n ξ i j).re := by
  unfold reL
  rw [ellH_apply, trace_single_mul]
  simp

theorem imL_apply (i j : Fin n) (ξ : Noise n) : imL n i j ξ = (gueMat n ξ i j).im := by
  unfold imL
  rw [ellH_apply, trace_single_mul]
  simp

theorem frob_gueMat_eq (ξ : Noise n) :
    frob n (gueMat n ξ) = ∑ i, ∑ j, (reL n i j ξ ^ 2 + imL n i j ξ ^ 2) := by
  unfold frob
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [reL_apply, imL_apply, ← Complex.normSq_add_mul_I, Complex.re_add_im, ← Complex.sq_norm]

theorem frob_integrable (s : ℝ≥0) : Integrable (fun ξ => frob n (gueMat n ξ)) (gueMeasureV n s) := by
  simp_rw [frob_gueMat_eq]
  refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
  exact (lin_sq_integrable n s _).add (lin_sq_integrable n s _)

theorem frob_nonneg' (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ frob n A := by
  unfold frob; positivity

theorem sqrt_frob_integrable (s : ℝ≥0) :
    Integrable (fun ξ => Real.sqrt (frob n (gueMat n ξ))) (gueMeasureV n s) := by
  refine ((frob_integrable n s).add (integrable_const 1)).mono' ?_ ?_
  · exact (continuous_frob.measurable.comp (measurable_gueMat n)).sqrt.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h0 := frob_nonneg' n (gueMat n ξ)
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (Real.sqrt (frob n (gueMat n ξ)) - 1), Real.sq_sqrt h0,
      Real.sqrt_nonneg (frob n (gueMat n ξ))]

end NoiseLaw

end SP365

-- ----- G7b -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section SecondDiff

variable {n : ℕ}

theorem qf_add_vec {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (u w : Fin n → ℂ) :
    qf A (u + w) = qf A u + qf A w + 2 * (star w ⬝ᵥ (A *ᵥ u)).re := by
  have e : star u ᵥ* A = star (A *ᵥ u) := by rw [Matrix.star_mulVec, hA.eq]
  have hsym : (star u ⬝ᵥ (A *ᵥ w)).re = (star w ⬝ᵥ (A *ᵥ u)).re := by
    rw [Matrix.dotProduct_mulVec, e, star_dot_swap (A *ᵥ u) w, Complex.conj_re]
  unfold qf
  rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [Complex.add_re]
  linarith [hsym]

theorem qf_one (x : Fin n → ℂ) : qf (1 : Matrix (Fin n) (Fin n) ℂ) x = nsq x := by
  unfold qf; rw [Matrix.one_mulVec, dot_self_nsq, Complex.ofReal_re]

theorem star_real_smul_dot (σ : ℝ) (y w : Fin n → ℂ) :
    star ((σ : ℂ) • y) ⬝ᵥ w = (σ : ℂ) * (star y ⬝ᵥ w) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]
  congr 1

theorem qf_real_smul (A : Matrix (Fin n) (Fin n) ℂ) (σ : ℝ) (x : Fin n → ℂ) :
    qf A ((σ : ℂ) • x) = σ ^ 2 * qf A x := by
  rw [SP360C.qf_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem qf_eigvec {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j : Fin n) :
    qf A ⇑(hA.eigenvectorBasis j) = hA.eigenvalues j := by
  rw [qf_eigen hA]
  simp_rw [eigvec_dot]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; rw [if_neg hi]; simp
  · simp

theorem nsq_eigvec' {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j : Fin n) :
    nsq ⇑(hA.eigenvectorBasis j) = 1 := by
  have h := eig_parseval hA ⇑(hA.eigenvectorBasis j)
  rw [← h]
  simp_rw [eigvec_dot]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; rw [if_neg hi]; simp
  · simp

variable (hn : 1 ≤ n)

/-- Coefficients of `H v₁` in the eigenbasis of `A`. -/
def hco {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (H : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) : ℂ :=
  star ⇑(hA.eigenvectorBasis j) ⬝ᵥ (H *ᵥ vtop hn hA)

/-- Distance of an eigenvalue to the top one. -/
def egap {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j : Fin n) : ℝ :=
  hA.eigenvalues (eEnum n (k0 hn)) - hA.eigenvalues j

def Seps {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (H : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) : ℝ :=
  ∑ j ∈ univ.erase (eEnum n (k0 hn)), ‖hco hn hA H j‖ ^ 2 / (egap hn hA j + ε)

def Yeps {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (H : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) : ℝ :=
  ∑ j ∈ univ.erase (eEnum n (k0 hn)), ‖hco hn hA H j‖ ^ 2 / (egap hn hA j + ε) ^ 2

theorem egap_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j : Fin n) :
    0 ≤ egap hn hA j := by
  have h := qf_le_top hn hA ⇑(hA.eigenvectorBasis j)
  rw [qf_eigvec, nsq_eigvec', mul_one, ← eigenvalues_eEnum hA] at h
  unfold egap; linarith

theorem Seps_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (H : Matrix (Fin n) (Fin n) ℂ)
    {ε : ℝ} (hε : 0 < ε) : 0 ≤ Seps hn hA H ε := by
  unfold Seps
  refine Finset.sum_nonneg (fun j _ => div_nonneg (by positivity) ?_)
  linarith [egap_nonneg hn hA j]

theorem Yeps_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (H : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) : 0 ≤ Yeps hn hA H ε := by
  unfold Yeps
  exact Finset.sum_nonneg (fun j _ => div_nonneg (by positivity) (by positivity))

/-- **Second difference of the top eigenvalue** (derivative-free form of the second-order
perturbation bound). -/
theorem second_diff {A H : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    2 * τ ^ 2 * Seps hn hA H ε / (1 + τ ^ 2 * Yeps hn hA H ε)
      ≤ ev n (k0 hn) (A + (τ : ℂ) • H) + ev n (k0 hn) (A + ((-τ : ℝ) : ℂ) • H)
        - 2 * ev n (k0 hn) A := by
  set j0 := eEnum n (k0 hn) with hj0
  set E := univ.erase j0 with hE
  set v : Fin n → (Fin n → ℂ) := fun j => ⇑(hA.eigenvectorBasis j) with hv
  set l1 := hA.eigenvalues j0 with hl1
  set g := egap hn hA with hg
  have hgε : ∀ j, 0 < g j + ε := fun j => by linarith [egap_nonneg hn hA j]
  set c : Fin n → ℂ := fun j => hco hn hA H j / ((g j + ε : ℝ) : ℂ) with hc
  set y : Fin n → ℂ := ∑ j ∈ E, c j • v j with hy
  have hv1 : vtop hn hA = v j0 := rfl
  have hcoef : ∀ j, star (v j) ⬝ᵥ y = if j ∈ E then c j else 0 := by
    intro j
    rw [hy, dotProduct_sum]
    simp_rw [dotProduct_smul, hv, eigvec_dot, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hcoef' : ∀ j, star ⇑(hA.eigenvectorBasis j) ⬝ᵥ y = if j ∈ E then c j else 0 := hcoef
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_63
  have hnc : ∀ j, ‖c j‖ ^ 2 = ‖hco hn hA H j‖ ^ 2 / (g j + ε) ^ 2 := by
    intro j
    rw [hc]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hgε j), div_pow]
  have hN : nsq y = Yeps hn hA H ε := by
    rw [← eig_parseval hA y]
    simp_rw [hcoef']
    rw [Yeps, ← hg]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ E)]
    have h2 : ∑ j ∈ univ.filter (fun j => j ∉ E), ‖(if j ∈ E then c j else 0)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_filter] at hj; rw [if_neg hj.2]; simp
    rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [if_pos hj, hnc]
  have hQA : qf A y = ∑ j ∈ E, hA.eigenvalues j * ‖c j‖ ^ 2 := by
    rw [qf_eigen hA y]
    simp_rw [hcoef']
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ E)]
    have h2 : ∑ j ∈ univ.filter (fun j => j ∉ E),
        hA.eigenvalues j * ‖(if j ∈ E then c j else 0)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_filter] at hj; rw [if_neg hj.2]; simp
    rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [if_pos hj]
  have hy1 : star y ⬝ᵥ v j0 = 0 := by
    rw [star_dot_swap, hcoef, if_neg (by simp [hE])]; simp
  have hdot : ∀ w, star y ⬝ᵥ w = ∑ j ∈ E, star (c j) * (star (v j) ⬝ᵥ w) := by
    intro w
    rw [hy, star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [star_smul, smul_dotProduct, smul_eq_mul]
  have hR : (star y ⬝ᵥ (H *ᵥ v j0)).re = Seps hn hA H ε := by
    rw [hdot, Complex.re_sum, Seps]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : star (v j) ⬝ᵥ (H *ᵥ v j0) = hco hn hA H j := rfl
    rw [this, hc]
    rw [star_div₀, RCLike.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
  have hAv : A *ᵥ v j0 = (l1 : ℂ) • v j0 := by
    rw [hv]; dsimp only; rw [hA.mulVec_eigenvectorBasis]
    funext i; simp [Complex.real_smul, hl1]
  have hl1e : ev n (k0 hn) A = l1 := by
    rw [ev_of_herm hA, hl1, hj0, eigenvalues_eEnum]
  have hnv : nsq (v j0) = 1 := nsq_eigvec' hA j0
  have hqv : qf A (v j0) = l1 := qf_eigvec hA j0
  -- the two test vectors
  have hx : ∀ σ : ℝ, nsq (v j0 + (σ : ℂ) • y) = 1 + σ ^ 2 * Yeps hn hA H ε := by
    intro σ
    rw [← qf_one, qf_add_vec (Matrix.isHermitian_one), qf_one, qf_one, hnv,
      Matrix.one_mulVec, star_real_smul_dot, hy1, mul_zero, Complex.zero_re, mul_zero, add_zero,
      ← qf_one, qf_real_smul, qf_one, hN]
  have hq : ∀ σ : ℝ, qf (A + (σ : ℂ) • H) (v j0 + (σ : ℂ) • y)
      = l1 + σ ^ 2 * qf A y + σ * (qf H (v j0) + σ ^ 2 * qf H y
          + 2 * σ * Seps hn hA H ε) := by
    intro σ
    rw [SP364.qf_add n, SP364.qf_smul n, qf_add_vec hA, qf_add_vec hH, qf_real_smul, qf_real_smul,
      star_real_smul_dot, star_real_smul_dot, hAv, dotProduct_smul, hy1, hqv]
    have e1 : ((σ : ℂ) * ((l1 : ℂ) • (0 : ℂ))).re = 0 := by simp
    have e2 : ((σ : ℂ) * (star y ⬝ᵥ (H *ᵥ v j0))).re = σ * Seps hn hA H ε := by
      rw [Complex.re_ofReal_mul, hR]
    rw [e1, e2]; ring
  have hev : ∀ σ : ℝ, (l1 + σ ^ 2 * qf A y + σ * (qf H (v j0) + σ ^ 2 * qf H y
          + 2 * σ * Seps hn hA H ε)) / (1 + σ ^ 2 * Yeps hn hA H ε)
        ≤ ev n (k0 hn) (A + (σ : ℂ) • H) := by
    intro σ
    have hM : (A + (σ : ℂ) • H).IsHermitian := by
      refine hA.add ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq]
      simp [Complex.conj_ofReal]
    have h := qf_le_top hn hM (v j0 + (σ : ℂ) • y)
    rw [hq, hx] at h
    rw [ev_of_herm hM]
    have hpos : 0 < 1 + σ ^ 2 * Yeps hn hA H ε := by
      have := Yeps_nonneg hn hA H ε; positivity
    rw [div_le_iff₀ hpos]; exact h
  have h1 := hev τ
  have h2 := hev (-τ)
  have hY := Yeps_nonneg hn hA H ε
  set Y := Yeps hn hA H ε
  set S := Seps hn hA H ε
  have hpos : 0 < 1 + τ ^ 2 * Y := by positivity
  rw [neg_sq] at h2
  -- the numerator after subtracting `2 λ₁`
  have hnum : S ≤ qf A y - l1 * Y + 2 * S := by
    rw [hQA, ← hN]
    have hNs : nsq y = ∑ j ∈ E, ‖c j‖ ^ 2 := by
      rw [hN]; exact Finset.sum_congr rfl (fun j _ => (hnc j).symm)
    rw [hNs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hS : S = ∑ j ∈ E, ‖hco hn hA H j‖ ^ 2 / (g j + ε) := rfl
    rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [hnc]
    have hgj : g j = l1 - hA.eigenvalues j := rfl
    have hgp := hgε j
    have hg0 : 0 ≤ g j := egap_nonneg hn hA j
    set h2 := ‖hco hn hA H j‖ ^ 2
    have hh : 0 ≤ h2 := by positivity
    rw [show hA.eigenvalues j = l1 - g j by rw [hgj]; ring]
    have key : (l1 - g j) * (h2 / (g j + ε) ^ 2) - l1 * (h2 / (g j + ε) ^ 2) + 2 * (h2 / (g j + ε))
        - h2 / (g j + ε) = h2 * ε / (g j + ε) ^ 2 := by
      field_simp; ring
    have : 0 ≤ h2 * ε / (g j + ε) ^ 2 := by positivity
    linarith
  rw [hl1e]
  have hX : (l1 + τ ^ 2 * qf A y + τ * (qf H (v j0) + τ ^ 2 * qf H y + 2 * τ * S))
        / (1 + τ ^ 2 * Y)
      + (l1 + τ ^ 2 * qf A y + -τ * (qf H (v j0) + τ ^ 2 * qf H y + 2 * -τ * S))
        / (1 + τ ^ 2 * Y) - 2 * l1
      = 2 * τ ^ 2 * (qf A y - l1 * Y + 2 * S) / (1 + τ ^ 2 * Y) := by
    field_simp; ring
  have hmono : 2 * τ ^ 2 * S / (1 + τ ^ 2 * Y)
      ≤ 2 * τ ^ 2 * (qf A y - l1 * Y + 2 * S) / (1 + τ ^ 2 * Y) := by
    apply div_le_div_of_nonneg_right _ hpos.le
    exact mul_le_mul_of_nonneg_left hnum (by positivity)
  have h2' : (l1 + τ ^ 2 * qf A y + -τ * (qf H (v j0) + τ ^ 2 * qf H y + 2 * -τ * S))
        / (1 + τ ^ 2 * Y) ≤ ev n (k0 hn) (A + ((-τ : ℝ) : ℂ) • H) := by
    convert h2 using 2
  linarith

end SecondDiff

end SP365

-- ----- G7c -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

private theorem wm__gh_jkivilin_536f7510_63 : True := trivial

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section Bilin

variable {n : ℕ}

/-- Hermitian part of `w u*`. -/
def herm2 (u w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (vecMulVec w (star u) + vecMulVec u (star w))

theorem herm2_herm (u w : Fin n → ℂ) : (herm2 u w).IsHermitian := by
  unfold herm2
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add]
  have h1 : ∀ a b : Fin n → ℂ, (vecMulVec a (star b))ᴴ = vecMulVec b (star a) := by
    intro a b; funext i j; simp [vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  rw [h1, h1, add_comm]
  congr 1
  simp [Complex.ext_iff]

theorem trace_outer_mul (a b : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    trace (vecMulVec a (star b) * M) = star b ⬝ᵥ (M *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem re_bilin (u w : Fin n → ℂ) (ξ : Noise n) :
    (star u ⬝ᵥ (gueMat n ξ *ᵥ w)).re = ellH n (herm2 u w) ξ := by
  rw [ellH_apply]
  unfold herm2
  rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add, trace_outer_mul, trace_outer_mul]
  have hG := gueMat_herm n ξ
  have e : star w ⬝ᵥ (gueMat n ξ *ᵥ u) = (starRingEnd ℂ) (star u ⬝ᵥ (gueMat n ξ *ᵥ w)) := by
    have e0 : star w ᵥ* gueMat n ξ = star (gueMat n ξ *ᵥ w) := by
      rw [Matrix.star_mulVec, hG.eq]
    rw [Matrix.dotProduct_mulVec, e0, star_dot_swap]
  rw [e, smul_eq_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

theorem frob_herm2 (u w : Fin n → ℂ) (hu : nsq u = 1) (hw : nsq w = 1) (huw : star u ⬝ᵥ w = 0) :
    frob n (herm2 u w) = 1 / 2 := by
  unfold frob herm2
  have hterm : ∀ i k, ‖((1 / 2 : ℂ) • (vecMulVec w (star u) + vecMulVec u (star w))) i k‖ ^ 2
      = (1 / 4) * (‖w i‖ ^ 2 * ‖u k‖ ^ 2 + ‖u i‖ ^ 2 * ‖w k‖ ^ 2
        + 2 * (w i * star (u i) * (w k * star (u k))).re) := by
    intro i k
    simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    rw [norm_mul, mul_pow]
    have h12 : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
    rw [h12, ← Complex.normSq_eq_norm_sq (w i * star (u k) + u i * star (w k)), Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    simp only [norm_mul, RCLike.star_def, Complex.norm_conj, map_mul, Complex.conj_conj]
    congr 1
    congr 1
    · ring
    · congr 1; ring
  simp_rw [hterm]
  have hsum : ∀ i, ∑ k, (1 / 4 : ℝ) * (‖w i‖ ^ 2 * ‖u k‖ ^ 2 + ‖u i‖ ^ 2 * ‖w k‖ ^ 2
        + 2 * (w i * star (u i) * (w k * star (u k))).re)
      = (1 / 4) * (‖w i‖ ^ 2 * nsq u + ‖u i‖ ^ 2 * nsq w
        + 2 * (w i * star (u i) * (∑ k, w k * star (u k))).re) := by
    intro i
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have e : (w i * star (u i) * ∑ k, w k * star (u k)).re
        = ∑ k, (w i * star (u i) * (w k * star (u k))).re := by
      rw [Finset.mul_sum, Complex.re_sum]
    rw [e]; rfl
  simp_rw [hsum]
  have hz : ∑ k, w k * star (u k) = 0 := by
    rw [← huw]; unfold dotProduct
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [mul_comm]
  rw [hz]
  simp only [mul_zero, Complex.zero_re, add_zero]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have h1 : ∑ i, ‖w i‖ ^ 2 = 1 := hw
  have h2 : ∑ i, ‖u i‖ ^ 2 = 1 := hu
  rw [h1, h2, hu, hw]
  norm_num

variable (s : ℝ≥0)

/-- The squared modulus of an off-diagonal bilinear form has mean `s`. -/
theorem bilin_sq_integral (u w : Fin n → ℂ) (hu : nsq u = 1) (hw : nsq w = 1)
    (huw : star u ⬝ᵥ w = 0) :
    Integrable (fun ξ => ‖star u ⬝ᵥ (gueMat n ξ *ᵥ w)‖ ^ 2) (gueMeasureV n s) ∧
    ∫ ξ, ‖star u ⬝ᵥ (gueMat n ξ *ᵥ w)‖ ^ 2 ∂(gueMeasureV n s) = s := by
  set u' : Fin n → ℂ := Complex.I • u with hu'
  have hsplit : ∀ ξ, ‖star u ⬝ᵥ (gueMat n ξ *ᵥ w)‖ ^ 2
      = (ellH n (herm2 u w) ξ) ^ 2 + (ellH n (herm2 u' w) ξ) ^ 2 := by
    intro ξ
    rw [← re_bilin, ← re_bilin, hu', star_smul, smul_dotProduct, smul_eq_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [RCLike.star_def, Complex.conj_I, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    ring
  have hu'1 : nsq u' = 1 := by
    rw [hu', nsq_smul, Complex.norm_I, hu]; ring
  have huw' : star u' ⬝ᵥ w = 0 := by
    rw [hu', star_smul, smul_dotProduct, huw, smul_zero]
  simp_rw [hsplit]
  refine ⟨(lin_sq_integrable n s _).add (lin_sq_integrable n s _), ?_⟩
  rw [integral_add (lin_sq_integrable n s _) (lin_sq_integrable n s _), lin_sq_integral,
    lin_sq_integral, gueVarV_ellH n s (herm2_herm u w), gueVarV_ellH n s (herm2_herm u' w),
    frob_herm2 u w hu hw huw, frob_herm2 u' w hu'1 hw huw']
  ring

end Bilin

end SP365
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_64

-- ----- G7d -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

private theorem wm__gh_jkivilin_536f7510_64 : True := trivial

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section Upper

variable (n : ℕ) (hn : 1 ≤ n)

/-- `Σ_{k ≥ 1} 1 / (λ₁ - λ_k + ε)` (sorted eigenvalues). -/
def Reps (ε : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ k ∈ univ.erase (k0 hn), 1 / (ev n (k0 hn) A - ev n k A + ε)

theorem measurable_Reps (ε : ℝ) : Measurable (Reps n hn ε) := by
  unfold Reps
  refine Finset.measurable_sum _ (fun k _ => ?_)
  exact measurable_const.div (((measurable_ev _).sub (measurable_ev _)).add measurable_const)

theorem ev_sub_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (k) :
    0 ≤ ev n (k0 hn) A - ev n k A := by
  rw [ev_of_herm hA, ev_of_herm hA]
  have : k0 hn ≤ k := by rw [Fin.le_def]; simp [k0]
  linarith [hA.eigenvalues₀_antitone this]

theorem Reps_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ Reps n hn ε A := by
  unfold Reps
  refine Finset.sum_nonneg (fun k _ => div_nonneg zero_le_one ?_)
  linarith [ev_sub_nonneg n hn hA k]

theorem Reps_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    Reps n hn ε A ≤ n / ε := by
  unfold Reps
  calc ∑ k ∈ univ.erase (k0 hn), 1 / (ev n (k0 hn) A - ev n k A + ε)
      ≤ ∑ k ∈ univ.erase (k0 hn), 1 / ε := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        exact one_div_le_one_div_of_le hε (by linarith [ev_sub_nonneg n hn hA k])
    _ ≤ ∑ k : Fin (Fintype.card (Fin n)), 1 / ε :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
    _ = n / ε := by simp [div_eq_mul_inv]

theorem sum_egap_eq_Reps {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (ε : ℝ) :
    ∑ j ∈ univ.erase (eEnum n (k0 hn)), 1 / (egap hn hA j + ε) = Reps n hn ε A := by
  unfold Reps egap
  have key : ∀ f : Fin n → ℝ, ∑ j ∈ univ.erase (eEnum n (k0 hn)), f j
      = ∑ k ∈ univ.erase (k0 hn), f (eEnum n k) := by
    intro f
    rw [Finset.sum_erase_eq_sub (mem_univ _), Finset.sum_erase_eq_sub (mem_univ _),
      Equiv.sum_comp (eEnum n) f]
  rw [key]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [ev_of_herm hA, ev_of_herm hA, eigenvalues_eEnum, eigenvalues_eEnum]

variable (s : ℝ≥0)

theorem continuous_hco {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (j : Fin n) :
    Continuous (fun H : Matrix (Fin n) (Fin n) ℂ => hco hn hA H j) := by
  unfold hco
  exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

theorem measurable_Seps {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (ε : ℝ) :
    Measurable (fun ξ : Noise n => Seps hn hA (gueMat n ξ) ε) := by
  unfold Seps
  refine Finset.measurable_sum _ (fun j _ => Measurable.div_const ?_ _)
  exact (((continuous_hco n hn hA j).norm.pow 2).measurable).comp (measurable_gueMat n)

theorem measurable_Yeps {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (ε : ℝ) :
    Measurable (fun ξ : Noise n => Yeps hn hA (gueMat n ξ) ε) := by
  unfold Yeps
  refine Finset.measurable_sum _ (fun j _ => Measurable.div_const ?_ _)
  exact (((continuous_hco n hn hA j).norm.pow 2).measurable).comp (measurable_gueMat n)

/-- **Mean of the second-order term**: `E_H S_ε(A, H) = s R_ε(A)`. -/
theorem Seps_integral {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ => Seps hn hA (gueMat n ξ) ε) (gueMeasureV n s) ∧
    ∫ ξ, Seps hn hA (gueMat n ξ) ε ∂(gueMeasureV n s) = s * Reps n hn ε A := by
  have hj : ∀ j ∈ univ.erase (eEnum n (k0 hn)),
      Integrable (fun ξ => ‖hco hn hA (gueMat n ξ) j‖ ^ 2) (gueMeasureV n s) ∧
      ∫ ξ, ‖hco hn hA (gueMat n ξ) j‖ ^ 2 ∂(gueMeasureV n s) = s := by
    intro j hj
    have hne : j ≠ eEnum n (k0 hn) := Finset.ne_of_mem_erase hj
    exact bilin_sq_integral s _ _ (nsq_eigvec' hA j) (nsq_vtop hn hA)
      (by unfold vtop; rw [eigvec_dot, if_neg hne])
  unfold Seps
  constructor
  · exact integrable_finsetSum _ (fun j h => (hj j h).1.div_const _)
  · rw [integral_finsetSum _ (fun j h => (hj j h).1.div_const _), ← sum_egap_eq_Reps n hn hA,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j h => ?_)
    rw [integral_div, (hj j h).2]; ring

/-- The top eigenvalue as a function of the noise. -/
def ftop (ξ : Noise n) : ℝ := ev n (k0 hn) (gueMat n ξ)

theorem measurable_ftop : Measurable (ftop n hn) := (measurable_ev _).comp (measurable_gueMat n)

theorem abs_ftop_le (ξ : Noise n) : |ftop n hn ξ| ≤ Real.sqrt (frob n (gueMat n ξ)) := by
  have hA := gueMat_herm n ξ
  have h := abs_qf_le_frob (gueMat n ξ) (vtop hn hA)
  rw [qf_vtop, nsq_vtop, mul_one] at h
  unfold ftop; rw [ev_of_herm hA]; exact h

theorem integrable_ftop : Integrable (ftop n hn) (gueMeasureV n s) := by
  refine (sqrt_frob_integrable n s).mono' (measurable_ftop n hn).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun ξ => by rw [Real.norm_eq_abs]; exact abs_ftop_le n hn ξ)

theorem ftop_smul {c : ℝ} (hc : 0 ≤ c) (ξ : Noise n) : ftop n hn (c • ξ) = c * ftop n hn ξ := by
  unfold ftop; rw [gueMat_smul, ev_top_smul hn hc]

theorem ftop_add_neg (ξ : Noise n) : 0 ≤ ftop n hn ξ + ftop n hn ((-1 : ℝ) • ξ) := by
  have hA := gueMat_herm n ξ
  have hB : ((( -1 : ℝ) : ℂ) • gueMat n ξ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; simp
  have h := qf_le_top hn hB (vtop hn hA)
  rw [SP364.qf_smul n, qf_vtop, nsq_vtop, mul_one] at h
  unfold ftop
  rw [gueMat_smul, ev_of_herm hA, ev_of_herm hB]
  linarith

theorem integral_ftop_nonneg (hs : 0 < (s : ℝ)) : 0 ≤ ∫ ξ, ftop n hn ξ ∂(gueMeasureV n s) := by
  have hsym : ∫ ξ, ftop n hn ((-1 : ℝ) • ξ) ∂(gueMeasureV n s) = ∫ ξ, ftop n hn ξ ∂(gueMeasureV n s) := by
    rw [← integral_map (measurable_const_smul _).aemeasurable
      (measurable_ftop n hn).aestronglyMeasurable, gueMeasureV_smul n s s (-1) (by ring)]
  have h2 : 0 ≤ ∫ ξ, (ftop n hn ξ + ftop n hn ((-1 : ℝ) • ξ)) ∂(gueMeasureV n s) :=
    integral_nonneg (fun ξ => ftop_add_neg n hn ξ)
  have hi2 : Integrable (fun ξ => ftop n hn ((-1 : ℝ) • ξ)) (gueMeasureV n s) := by
    have := integrable_ftop n hn s
    rw [← gueMeasureV_smul n s s (-1) (by ring)] at this
    exact (integrable_map_measure (measurable_ftop n hn).aestronglyMeasurable
      (measurable_const_smul _).aemeasurable).1 this
  rw [integral_add (integrable_ftop n hn s) hi2, hsym] at h2
  linarith

theorem measurable_shift (τ : ℝ) : Measurable (fun p : Noise n × Noise n => p.1 + τ • p.2) := by
  fun_prop

theorem integral_ftop_shift (τ : ℝ) :
    Integrable (fun p : Noise n × Noise n => ftop n hn (p.1 + τ • p.2))
      ((gueMeasureV n s).prod (gueMeasureV n s)) ∧
    ∫ p, ftop n hn (p.1 + τ • p.2) ∂((gueMeasureV n s).prod (gueMeasureV n s))
      = Real.sqrt (1 + τ ^ 2) * ∫ ξ, ftop n hn ξ ∂(gueMeasureV n s) := by
  set t : ℝ≥0 := ⟨(1 + τ ^ 2) * s, by positivity⟩ with ht
  have hlaw := gueMeasureV_add n s t τ rfl
  have hsc : (gueMeasureV n s).map (fun ξ => Real.sqrt (1 + τ ^ 2) • ξ) = gueMeasureV n t :=
    gueMeasureV_smul n s t _ (by rw [Real.sq_sqrt (by positivity)]; rfl)
  constructor
  · have := integrable_ftop n hn t
    rw [← hlaw] at this
    exact (integrable_map_measure (measurable_ftop n hn).aestronglyMeasurable
      (measurable_shift n τ).aemeasurable).1 this
  · rw [← integral_map (measurable_shift n τ).aemeasurable (measurable_ftop n hn).aestronglyMeasurable,
      hlaw, ← hsc, integral_map (measurable_const_smul _).aemeasurable
      (measurable_ftop n hn).aestronglyMeasurable]
    simp_rw [ftop_smul n hn (Real.sqrt_nonneg _)]
    rw [integral_const_mul]

/-- The symmetric second difference of the top eigenvalue in direction `ξ'`. -/
def Dl (τ : ℝ) (p : Noise n × Noise n) : ℝ :=
  ftop n hn (p.1 + τ • p.2) + ftop n hn (p.1 + (-τ) • p.2) - 2 * ftop n hn p.1

theorem measurable_Dl (τ : ℝ) : Measurable (Dl n hn τ) := by
  unfold Dl
  exact (((measurable_ftop n hn).comp (measurable_shift n τ)).add
    ((measurable_ftop n hn).comp (measurable_shift n (-τ)))).sub
    (measurable_const.mul ((measurable_ftop n hn).comp measurable_fst))

theorem Dl_integral (τ : ℝ) :
    Integrable (Dl n hn τ) ((gueMeasureV n s).prod (gueMeasureV n s)) ∧
    ∫ p, Dl n hn τ p ∂((gueMeasureV n s).prod (gueMeasureV n s))
      = 2 * (Real.sqrt (1 + τ ^ 2) - 1) * ∫ ξ, ftop n hn ξ ∂(gueMeasureV n s) := by
  obtain ⟨i1, e1⟩ := integral_ftop_shift n hn s τ
  obtain ⟨i2, e2⟩ := integral_ftop_shift n hn s (-τ)
  have i3 : Integrable (fun p : Noise n × Noise n => 2 * ftop n hn p.1)
      ((gueMeasureV n s).prod (gueMeasureV n s)) :=
    ((integrable_ftop n hn s).comp_fst (gueMeasureV n s)).const_mul 2
  unfold Dl
  refine ⟨(i1.add i2).sub i3, ?_⟩
  have i12 : Integrable (fun p : Noise n × Noise n =>
      ftop n hn (p.1 + τ • p.2) + ftop n hn (p.1 + (-τ) • p.2))
      ((gueMeasureV n s).prod (gueMeasureV n s)) := i1.add i2
  rw [integral_sub i12 i3, integral_add i1 i2, e1, e2, integral_const_mul,
    integral_fun_fst]
  simp only [probReal_univ, one_smul, neg_sq]
  ring

/-- Pointwise lower bound for the second difference. -/
def Gq (τ ε : ℝ) (ξ ξ' : Noise n) : ℝ :=
  2 * Seps hn (gueMat_herm n ξ) (gueMat n ξ') ε
    / (1 + τ ^ 2 * Yeps hn (gueMat_herm n ξ) (gueMat n ξ') ε)

theorem Gq_nonneg (τ : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ ξ' : Noise n) : 0 ≤ Gq n hn τ ε ξ ξ' := by
  unfold Gq
  have := Seps_nonneg hn (gueMat_herm n ξ) (gueMat n ξ') hε
  have := Yeps_nonneg hn (gueMat_herm n ξ) (gueMat n ξ') ε
  positivity

theorem Gq_le (τ : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ ξ' : Noise n) :
    Gq n hn τ ε ξ ξ' ≤ 2 * Seps hn (gueMat_herm n ξ) (gueMat n ξ') ε := by
  unfold Gq
  have h1 := Seps_nonneg hn (gueMat_herm n ξ) (gueMat n ξ') hε
  have h2 := Yeps_nonneg hn (gueMat_herm n ξ) (gueMat n ξ') ε
  apply div_le_self (by positivity)
  nlinarith [sq_nonneg τ]

theorem Dl_ge (τ : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ ξ' : Noise n) :
    τ ^ 2 * Gq n hn τ ε ξ ξ' ≤ Dl n hn τ (ξ, ξ') := by
  have h := second_diff hn (gueMat_herm n ξ) (gueMat_herm n ξ') hε τ
  unfold Dl ftop Gq
  simp only
  rw [gueMat_add, gueMat_add, gueMat_smul, gueMat_smul]
  calc τ ^ 2 * (2 * Seps hn (gueMat_herm n ξ) (gueMat n ξ') ε
        / (1 + τ ^ 2 * Yeps hn (gueMat_herm n ξ) (gueMat n ξ') ε))
      = 2 * τ ^ 2 * Seps hn (gueMat_herm n ξ) (gueMat n ξ') ε
        / (1 + τ ^ 2 * Yeps hn (gueMat_herm n ξ) (gueMat n ξ') ε) := by ring
    _ ≤ _ := h

theorem measurable_Gq (τ : ℝ) {ε : ℝ} (ξ : Noise n) : Measurable (Gq n hn τ ε ξ) := by
  unfold Gq
  exact (measurable_const.mul (measurable_Seps n hn _ ε)).div
    (measurable_const.add (measurable_const.mul (measurable_Yeps n hn _ ε)))

/-- For fixed `ξ`, `E_{ξ'} G_τ → 2 s R_ε(A(ξ))` as `τ → 0`. -/
theorem Gq_tendsto {ε : ℝ} (hε : 0 < ε) (ξ : Noise n) :
    Tendsto (fun k : ℕ => ∫ ξ', Gq n hn (1 / ((k : ℝ) + 1)) ε ξ ξ' ∂(gueMeasureV n s)) atTop
      (𝓝 (2 * (s * Reps n hn ε (gueMat n ξ)))) := by
  obtain ⟨hint, hval⟩ := Seps_integral n hn s (gueMat_herm n ξ) hε
  rw [← hval, ← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence (fun ξ' => 2 * Seps hn (gueMat_herm n ξ) (gueMat n ξ') ε)
    (fun k => (measurable_Gq n hn _ ξ).aestronglyMeasurable) (hint.const_mul 2) ?_ ?_
  · intro k
    refine Filter.Eventually.of_forall (fun ξ' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Gq_nonneg n hn _ hε ξ ξ')]
    exact Gq_le n hn _ hε ξ ξ'
  · refine Filter.Eventually.of_forall (fun ξ' => ?_)
    unfold Gq
    have ht : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      rwa [show (0 : ℝ) ^ 2 = 0 by norm_num] at this
    have hc : Tendsto (fun k : ℕ => 1 + (1 / ((k : ℝ) + 1)) ^ 2 *
        Yeps hn (gueMat_herm n ξ) (gueMat n ξ') ε) atTop (𝓝 1) := by
      have := (ht.mul_const (Yeps hn (gueMat_herm n ξ) (gueMat n ξ') ε)).const_add 1
      rwa [zero_mul, add_zero] at this
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_65
    have h3 := (tendsto_const_nhds (x := 2 * Seps hn (gueMat_herm n ξ) (gueMat n ξ') ε)).div hc
      one_ne_zero
    rw [div_one] at h3
    exact h3

end Upper

end SP365

-- ----- G7e -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

private theorem wm__gh_jkivilin_536f7510_65 : True := trivial

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section UpperMain

variable (n : ℕ) (hn : 1 ≤ n) (s : ℝ≥0)

theorem Reps_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ => Reps n hn ε (gueMat n ξ)) (gueMeasureV n s) := by
  refine Integrable.of_bound ((measurable_Reps n hn ε).comp (measurable_gueMat n)).aestronglyMeasurable
    (n / ε) (Filter.Eventually.of_forall (fun ξ => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (Reps_nonneg n hn (gueMat_herm n ξ) hε)]
  exact Reps_le n hn (gueMat_herm n ξ) hε

theorem sqrt_one_add_sq_le (τ : ℝ) : 2 * (Real.sqrt (1 + τ ^ 2) - 1) ≤ τ ^ 2 := by
  have h : Real.sqrt (1 + τ ^ 2) ≤ 1 + τ ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (τ ^ 2)]
  linarith

/-- **G7, the upper estimate (B11)**: `2 s E R_ε(A) ≤ E λ₁(A)` for every `ε > 0`. -/
theorem upper_estimate (hs : 0 < (s : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    2 * s * ∫ ξ, Reps n hn ε (gueMat n ξ) ∂(gueMeasureV n s)
      ≤ ∫ ξ, ftop n hn ξ ∂(gueMeasureV n s) := by
  set μ := gueMeasureV n s with hμ
  set τ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hτ
  have hτpos : ∀ k, 0 < τ k := fun k => by simp only [hτ]; positivity
  set a : ℕ → Noise n → ℝ := fun k ξ => (∫ ξ', Dl n hn (τ k) (ξ, ξ') ∂μ) / τ k ^ 2 with ha
  have hEf := integral_ftop_nonneg n hn s hs
  -- integrability of the inner functions
  have hpt : ∀ᵐ ξ ∂μ, ∀ k, Integrable (fun ξ' => Dl n hn (τ k) (ξ, ξ')) μ := by
    rw [ae_all_iff]
    intro k
    exact (Dl_integral n hn s (τ k)).1.prod_right_ae
  have hGint : ∀ k ξ, Integrable (fun ξ' => Gq n hn (τ k) ε ξ ξ') μ := by
    intro k ξ
    refine ((Seps_integral n hn s (gueMat_herm n ξ) hε).1.const_mul 2).mono'
      (measurable_Gq n hn _ ξ).aestronglyMeasurable (Filter.Eventually.of_forall (fun ξ' => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (Gq_nonneg n hn _ hε ξ ξ')]
    exact Gq_le n hn _ hε ξ ξ'
  have hlow : ∀ᵐ ξ ∂μ, ∀ k, ∫ ξ', Gq n hn (τ k) ε ξ ξ' ∂μ ≤ a k ξ := by
    filter_upwards [hpt] with ξ hξ
    intro k
    simp only [ha]
    rw [le_div_iff₀ (pow_pos (hτpos k) 2), mul_comm, ← integral_const_mul]
    exact integral_mono ((hGint k ξ).const_mul _) (hξ k) (fun ξ' => Dl_ge n hn (τ k) hε ξ ξ')
  have hlim : ∀ᵐ ξ ∂μ, ENNReal.ofReal (2 * (s * Reps n hn ε (gueMat n ξ)))
      ≤ liminf (fun k => ENNReal.ofReal (a k ξ)) atTop := by
    filter_upwards [hlow] with ξ hξ
    have ht := Gq_tendsto n hn s hε ξ
    have ht2 := (ENNReal.continuous_ofReal.tendsto _).comp ht
    rw [← ht2.liminf_eq]
    exact liminf_le_liminf (Filter.Eventually.of_forall (fun k => ENNReal.ofReal_le_ofReal (hξ k)))
  have hDl0 : ∀ k p, 0 ≤ Dl n hn (τ k) p := by
    intro k p
    exact le_trans (mul_nonneg (sq_nonneg _) (Gq_nonneg n hn _ hε p.1 p.2)) (Dl_ge n hn (τ k) hε p.1 p.2)
  have ha0 : ∀ k ξ, 0 ≤ a k ξ := fun k ξ =>
    div_nonneg (integral_nonneg (fun ξ' => hDl0 k (ξ, ξ'))) (sq_nonneg _)
  have hameas : ∀ k, Measurable (a k) := by
    intro k
    exact ((measurable_Dl n hn (τ k)).stronglyMeasurable.integral_prod_right'
      (ν := μ)).measurable.div_const _
  have haint : ∀ k, Integrable (a k) μ := fun k =>
    (Dl_integral n hn s (τ k)).1.integral_prod_left.div_const _
  have hak : ∀ k, ∫⁻ ξ, ENNReal.ofReal (a k ξ) ∂μ ≤ ENNReal.ofReal (∫ ξ, ftop n hn ξ ∂μ) := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (haint k) (Filter.Eventually.of_forall (ha0 k))]
    apply ENNReal.ofReal_le_ofReal
    simp only [ha]
    rw [integral_div, ← integral_prod _ (Dl_integral n hn s (τ k)).1, (Dl_integral n hn s (τ k)).2,
      div_le_iff₀ (pow_pos (hτpos k) 2)]
    have := sqrt_one_add_sq_le (τ k)
    nlinarith
  have hfatou := lintegral_liminf_le (μ := μ) (u := atTop)
    (fun k => ENNReal.measurable_ofReal.comp (hameas k))
  have hchain : ∫⁻ ξ, ENNReal.ofReal (2 * (s * Reps n hn ε (gueMat n ξ))) ∂μ
      ≤ ENNReal.ofReal (∫ ξ, ftop n hn ξ ∂μ) := by
    calc _ ≤ ∫⁻ ξ, liminf (fun k => ENNReal.ofReal (a k ξ)) atTop ∂μ := lintegral_mono_ae hlim
      _ ≤ liminf (fun k => ∫⁻ ξ, ENNReal.ofReal (a k ξ) ∂μ) atTop := hfatou
      _ ≤ _ := liminf_le_of_frequently_le' (Filter.Frequently.of_forall hak)
  have hRint := Reps_integrable n hn s hε
  have hnn : 0 ≤ᵐ[μ] fun ξ => 2 * (s * Reps n hn ε (gueMat n ξ)) :=
    Filter.Eventually.of_forall (fun ξ => by
      have := Reps_nonneg n hn (gueMat_herm n ξ) hε
      simp only [Pi.zero_apply]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal ((hRint.const_mul _).const_mul _) hnn,
    ENNReal.ofReal_le_ofReal_iff hEf, integral_const_mul, integral_const_mul] at hchain
  linarith

end UpperMain

end SP365

-- ----- H1 -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section SimpleTopAS

variable {b : ℕ}

theorem Reps_of_not_simple (hb : 2 ≤ b) {A : Matrix (Fin b) (Fin b) ℂ} (hA : A.IsHermitian)
    (hns : ¬ SimpleTop hb A) {ε : ℝ} (hε : 0 < ε) : 1 / ε ≤ Reps b (by omega) ε A := by
  have hn : 1 ≤ b := by omega
  have heq : ev b (k0 hn) A - ev b (kSnd hb) A = 0 := by
    have h1 : hA.eigenvalues₀ (kTop hb) ≤ hA.eigenvalues₀ (kSnd hb) := by
      by_contra h; exact hns ⟨hA, lt_of_not_ge h⟩
    have h2 := ev_sub_nonneg b hn hA (kSnd hb)
    rw [ev_of_herm hA, ev_of_herm hA] at h2 ⊢
    have : k0 hn = kTop hb := rfl
    rw [this] at h2 ⊢
    linarith
  have hmem : kSnd hb ∈ univ.erase (k0 hn) := by
    rw [Finset.mem_erase]; refine ⟨?_, mem_univ _⟩
    intro h; have := congrArg Fin.val h; simp [kSnd, k0] at this
  unfold Reps
  have := Finset.single_le_sum (f := fun k => 1 / (ev b (k0 hn) A - ev b k A + ε))
    (fun k _ => div_nonneg zero_le_one (by linarith [ev_sub_nonneg b hn hA k])) hmem
  rw [heq, zero_add] at this
  exact this

/-- **H1. The top eigenvalue of the GUE is a.s. simple.** -/
theorem simple_ae (hb : 2 ≤ b) : ∀ᵐ A ∂(gueLaw b), SimpleTop hb A := by
  have hn : 1 ≤ b := by omega
  set s : ℝ≥0 := (b : ℝ≥0)⁻¹ with hsdef
  have hs : 0 < (s : ℝ) := by
    simp only [hsdef, NNReal.coe_inv, NNReal.coe_natCast]; positivity
  set μ := gueMeasureV b s with hμ
  set C : ℝ := (∫ ξ, ftop b hn ξ ∂μ) / (2 * s) with hC
  have hC0 : 0 ≤ C := div_nonneg (integral_ftop_nonneg b hn s hs) (by positivity)
  set T : Set (Matrix (Fin b) (Fin b) ℂ) :=
    {A | ¬ A.IsHermitian} ∪ {A | ev b (kTop hb) A ≤ ev b (kSnd hb) A} with hT
  have hTm : MeasurableSet T :=
    (measurableSet_herm b).compl.union (measurableSet_le (measurable_ev _) (measurable_ev _))
  have hsub : {A : Matrix (Fin b) (Fin b) ℂ | ¬ SimpleTop hb A} ⊆ T := by
    intro A hA
    by_cases hH : A.IsHermitian
    · right
      simp only [Set.mem_setOf_eq]
      rw [ev_of_herm hH, ev_of_herm hH]
      by_contra h; exact hA ⟨hH, lt_of_not_ge h⟩
    · left; exact hH
  have hbound : ∀ ε > 0, μ.real (gueMat b ⁻¹' T) ≤ ε * C := by
    intro ε hε
    have hpre : gueMat b ⁻¹' T ⊆ {ξ | 1 / ε ≤ Reps b hn ε (gueMat b ξ)} := by
      intro ξ hξ
      have hH := gueMat_herm b ξ
      have hns : ¬ SimpleTop hb (gueMat b ξ) := by
        rintro ⟨hH', hlt⟩
        rcases hξ with h | h
        · exact h hH
        · simp only [Set.mem_setOf_eq] at h
          rw [ev_of_herm hH', ev_of_herm hH'] at h
          linarith
      exact Reps_of_not_simple hb hH hns hε
    have hM := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun ξ => Reps_nonneg b hn (gueMat_herm b ξ) hε))
      (Reps_integrable b hn s hε) (1 / ε)
    have hU := upper_estimate b hn s hs hε
    have hR : ∫ ξ, Reps b hn ε (gueMat b ξ) ∂μ ≤ C := by
      rw [hC, le_div_iff₀ (by positivity)]; linarith
    have hmono : μ.real (gueMat b ⁻¹' T) ≤ μ.real {ξ | 1 / ε ≤ Reps b hn ε (gueMat b ξ)} :=
      measureReal_mono hpre
    have : 1 / ε * μ.real (gueMat b ⁻¹' T) ≤ C := by
      calc 1 / ε * μ.real (gueMat b ⁻¹' T)
          ≤ 1 / ε * μ.real {ξ | 1 / ε ≤ Reps b hn ε (gueMat b ξ)} :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ _ := hM
        _ ≤ C := hR
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hε] at this
    linarith
  have hzero : μ.real (gueMat b ⁻¹' T) = 0 := by
    apply le_antisymm _ measureReal_nonneg
    by_contra h
    push_neg at h
    set x := μ.real (gueMat b ⁻¹' T)
    have h1 := hbound (x / (2 * (C + 1))) (by positivity)
    have h2 : x / (2 * (C + 1)) * C < x := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hT0 : gueLaw b T = 0 := by
    rw [gueLaw, Measure.map_apply (measurable_gueMat b) hTm, gueMeasure_eq]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hzero
  rw [ae_iff]
  exact measure_mono_null hsub hT0

/-- **Part H: `HypHaar` holds for every `b ≥ 2`.** -/
theorem hypHaar (b : ℕ) (hb : 2 ≤ b) : HypHaar b hb := hypHaar_of_simple hb (simple_ae hb)

end SimpleTopAS

end SP365

-- ----- GA -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section Blocks

variable {n : ℕ}

/-- The first coordinate vector, for every size (empty for size `0`). -/
def e0v (n : ℕ) : Fin n → ℂ := fun i => if (i : ℕ) = 0 then 1 else 0

/-- `[[a, c*], [c, M]]`. -/
def blk (a : ℂ) (c : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => Fin.cases (Fin.cases a (fun j' => star (c j')) j)
    (fun i' => Fin.cases (c i') (fun j' => M i' j') j) i

@[simp] theorem blk_zero_zero (a : ℂ) (c : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    blk a c M 0 0 = a := rfl
@[simp] theorem blk_zero_succ (a : ℂ) (c : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    blk a c M 0 j.succ = star (c j) := rfl
@[simp] theorem blk_succ_zero (a : ℂ) (c : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    blk a c M i.succ 0 = c i := rfl
@[simp] theorem blk_succ_succ (a : ℂ) (c : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    blk a c M i.succ j.succ = M i j := rfl
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_66

/-- `[[a, r e₀*], [r e₀, M]]` with real `a`, `r`. -/
def arrow (a r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  blk (a : ℂ) ((r : ℂ) • e0v n) M

/-- `diag(1, U)`. -/
def dg (U : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := blk 1 0 U

private theorem wm__gh_jkivilin_536f7510_66 : True := trivial

theorem blk_conjTranspose (a : ℂ) (c : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (blk a c M)ᴴ = blk (star a) c Mᴴ := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.conjTranspose_apply]

theorem dg_conjTranspose (U : Matrix (Fin n) (Fin n) ℂ) : (dg U)ᴴ = dg Uᴴ := by
  unfold dg; rw [blk_conjTranspose]; simp

theorem dg_mul (U V : Matrix (Fin n) (Fin n) ℂ) : dg U * dg V = dg (U * V) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [dg, Matrix.mul_apply, Fin.sum_univ_succ]

theorem dg_one : dg (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [dg, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

theorem dg_unitary {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    dg U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, dg_conjTranspose, dg_mul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [hU, dg_one]

theorem dg_e0 (U : Matrix (Fin n) (Fin n) ℂ) : dg U *ᵥ e0v (n + 1) = e0v (n + 1) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [dg, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e0v]

/-- Conjugating `[[a, c*], [c, M]]` by `diag(1, U)`. -/
theorem dg_conj_blk (U : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) (c : Fin n → ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    dg U * blk a c M * (dg U)ᴴ = blk a (U *ᵥ c) (U * M * Uᴴ) := by
  rw [dg_conjTranspose]
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [dg, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, star_sum,
      Matrix.conjTranspose_apply, mul_comm]
  · simp [dg, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec, dotProduct]
  · simp only [dg, Matrix.mul_apply, Fin.sum_univ_succ, blk_succ_zero, blk_zero_succ,
      blk_succ_succ, blk_zero_zero, Pi.zero_apply, star_zero, mul_zero, zero_mul, zero_add,
      blk_succ_succ]

/-- The Gaussian matrix of size `n + 1` from its first row/column and its minor. -/
theorem gueMat_blk (ξ : Noise (n + 1)) :
    gueMat (n + 1) ξ = blk ((splitL n ξ).1.1 : ℂ) (wOf (splitL n ξ).1) (gueMat n (splitL n ξ).2) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rw [gueMat_00]; rfl
  · rw [gueMat_0s, blk_zero_succ]
    unfold wOf
    apply Complex.ext <;> simp
  · rw [gueMat_s0, blk_succ_zero]; rfl
  · rw [gueMat_ss, blk_succ_succ]

theorem measurable_blk :
    Measurable (fun p : ℂ × (Fin n → ℂ) × Matrix (Fin n) (Fin n) ℂ => blk p.1 p.2.1 p.2.2) := by
  apply Measurable.of_eval_matrix
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp only [blk_zero_zero]; fun_prop
  · simp only [blk_zero_succ]
    exact continuous_star.measurable.comp ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
  · simp only [blk_succ_zero]
    exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  · simp only [blk_succ_succ]
    exact (measurable_entry i j).comp (measurable_snd.comp measurable_snd)

theorem measurable_wOf : Measurable (fun f : First n => wOf f) := by
  apply Measurable.of_eval
  intro j
  unfold wOf
  have : (fun f : First n => (⟨(f.2 j).1, -(f.2 j).2⟩ : ℂ))
      = (fun f : First n => ((f.2 j).1 : ℂ) + (((-(f.2 j).2 : ℝ)) : ℂ) * Complex.I) := by
    funext f; apply Complex.ext <;> simp
  rw [this]; fun_prop

end Blocks

section Tri

/-- **The tridiagonal model**: diagonal the diagonal noise, below/above the diagonal the norm of
the strict upper part of each row of the noise. -/
def tri : (n : ℕ) → Noise n → Matrix (Fin n) (Fin n) ℂ
  | 0, _ => 0
  | n + 1, ξ => arrow (splitL n ξ).1.1 (Real.sqrt (nsq (wOf (splitL n ξ).1))) (tri n (splitL n ξ).2)

theorem tri_succ (n : ℕ) (ξ : Noise (n + 1)) :
    tri (n + 1) ξ = arrow (splitL n ξ).1.1 (Real.sqrt (nsq (wOf (splitL n ξ).1)))
      (tri n (splitL n ξ).2) := rfl

theorem measurable_arrow {n : ℕ} :
    Measurable (fun p : ℝ × ℝ × Matrix (Fin n) (Fin n) ℂ => arrow p.1 p.2.1 p.2.2) := by
  have : (fun p : ℝ × ℝ × Matrix (Fin n) (Fin n) ℂ => arrow p.1 p.2.1 p.2.2)
      = (fun p : ℂ × (Fin n → ℂ) × Matrix (Fin n) (Fin n) ℂ => blk p.1 p.2.1 p.2.2) ∘
        (fun p : ℝ × ℝ × Matrix (Fin n) (Fin n) ℂ => ((p.1 : ℂ), (p.2.1 : ℂ) • e0v n, p.2.2)) := rfl
  rw [this]
  refine measurable_blk.comp ?_
  refine (Complex.measurable_ofReal.comp measurable_fst).prodMk
    (((Complex.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).smul_const _).prodMk
      (measurable_snd.comp measurable_snd))

theorem measurable_tri : ∀ n : ℕ, Measurable (tri n)
  | 0 => measurable_const
  | n + 1 => by
    have : tri (n + 1) = (fun p : ℝ × ℝ × Matrix (Fin n) (Fin n) ℂ => arrow p.1 p.2.1 p.2.2) ∘
        (fun ξ => ((splitL n ξ).1.1, Real.sqrt (nsq (wOf (splitL n ξ).1)), tri n (splitL n ξ).2)) := rfl
    rw [this]
    refine measurable_arrow.comp ?_
    have hs := (splitL n).continuous.measurable
    refine (measurable_fst.comp (measurable_fst.comp hs)).prodMk
      (((measurable_nsq.comp (measurable_wOf.comp (measurable_fst.comp hs))).sqrt).prodMk
        ((measurable_tri n).comp (measurable_snd.comp hs)))

theorem arrow_herm {n : ℕ} (a r : ℝ) {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    (arrow a r M).IsHermitian := by
  unfold arrow
  rw [Matrix.IsHermitian, blk_conjTranspose, hM.eq]
  simp [Complex.conj_ofReal]

theorem tri_herm : ∀ (n : ℕ) (ξ : Noise n), (tri n ξ).IsHermitian
  | 0, ξ => by ext i; exact i.elim0
  | n + 1, ξ => arrow_herm _ _ (tri_herm n _)

/-- A unitary turning `w` into `‖w‖ e₀`. -/
theorem exists_rot : ∀ (n : ℕ) (w : Fin n → ℂ), ∃ W ∈ Matrix.unitaryGroup (Fin n) ℂ,
    Wᴴ *ᵥ w = ((Real.sqrt (nsq w) : ℝ) : ℂ) • e0v n
  | 0, w => ⟨1, one_mem _, by funext i; exact i.elim0⟩
  | m + 1, w => by
    by_cases hw : nsq w = 0
    · have hw0 : w = 0 := by
        funext i
        have : ‖w i‖ ^ 2 = 0 := by
          have hle : ‖w i‖ ^ 2 ≤ nsq w :=
            Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun j _ => by positivity) (mem_univ i)
          have : 0 ≤ ‖w i‖ ^ 2 := by positivity
          linarith
        simpa using this
      refine ⟨1, one_mem _, ?_⟩
      rw [hw, Real.sqrt_zero, hw0]; simp
    · have hpos : 0 < nsq w := lt_of_le_of_ne (by unfold nsq; positivity) (Ne.symm hw)
      set c : ℝ := (Real.sqrt (nsq w))⁻¹ with hc
      have hu : nsq ((c : ℂ) • w) = 1 := by
        rw [nsq_smul_real, hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      obtain ⟨W, hW, hWe⟩ := exists_unitary_col m hu
      refine ⟨W, hW, ?_⟩
      have h1 : Wᴴ * W = 1 := (unitary_conj_mul (m + 1) hW).1
      have hinv : Wᴴ *ᵥ ((c : ℂ) • w) = Pi.single 0 1 := by
        rw [← hWe, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      have hcs : Real.sqrt (nsq w) * c = 1 := by
        rw [hc, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne']
      have hw' : w = ((Real.sqrt (nsq w) : ℝ) : ℂ) • ((c : ℂ) • w) := by
        rw [smul_smul, ← Complex.ofReal_mul, hcs]; simp
      conv_lhs => rw [hw']
      rw [Matrix.mulVec_smul, hinv]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [e0v, Pi.single_apply, Fin.succ_ne_zero]

/-- Invariance under unitaries fixing the first coordinate vector. -/
def Inv0 {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, U *ᵥ e0v n = e0v n → ∀ A, F (U * A * Uᴴ) = F A

theorem inv0_arrow {n : ℕ} {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → ℝ≥0∞} (hF : Inv0 F)
    (a r : ℝ) : Inv0 (fun M : Matrix (Fin n) (Fin n) ℂ => F (arrow a r M)) := by
  intro U hU he M
  simp only
  have := hF (dg U) (dg_unitary hU) (dg_e0 U) (arrow a r M)
  rw [← this]
  unfold arrow
  rw [dg_conj_blk, Matrix.mulVec_smul, he]

/-- **G1. Tridiagonal coupling.** Every measurable function of the matrix that is invariant under
unitaries fixing `e₀` has the same integral at the Gaussian matrix and at the tridiagonal model,
over the same noise. -/
theorem coupling (s : ℝ≥0) : ∀ (n : ℕ) (F : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞), Measurable F →
    Inv0 F → ∫⁻ ξ, F (gueMat n ξ) ∂(gueMeasureV n s) = ∫⁻ ξ, F (tri n ξ) ∂(gueMeasureV n s)
  | 0, F, _, _ => by
    congr 1; funext ξ; congr 1; ext i; exact i.elim0
  | n + 1, F, hF, hI => by
    have hsplit := splitL_preserving n s
    set g1 : First n × Noise n → ℝ≥0∞ :=
      fun p => F (blk (p.1.1 : ℂ) (wOf p.1) (gueMat n p.2)) with hg1
    set g2 : First n × Noise n → ℝ≥0∞ :=
      fun p => F (arrow p.1.1 (Real.sqrt (nsq (wOf p.1))) (tri n p.2)) with hg2
    have hg1m : Measurable g1 := by
      refine hF.comp (measurable_blk.comp
        (f := fun p : First n × Noise n => ((p.1.1 : ℂ), wOf p.1, gueMat n p.2)) ?_)
      exact (Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_wOf.comp measurable_fst).prodMk ((measurable_gueMat n).comp measurable_snd))
    have hg2m : Measurable g2 := by
      refine hF.comp (measurable_arrow.comp
        (f := fun p : First n × Noise n => (p.1.1, Real.sqrt (nsq (wOf p.1)), tri n p.2)) ?_)
      exact (measurable_fst.comp measurable_fst).prodMk
        (((measurable_nsq.comp (measurable_wOf.comp measurable_fst)).sqrt).prodMk
          ((measurable_tri n).comp measurable_snd))
    have e1 : (fun ξ => F (gueMat (n + 1) ξ)) = fun ξ => g1 (splitL n ξ) := by
      funext ξ; simp only [hg1]; rw [gueMat_blk]
    have e2 : (fun ξ => F (tri (n + 1) ξ)) = fun ξ => g2 (splitL n ξ) := rfl
    rw [e1, e2, hsplit.lintegral_comp hg1m, hsplit.lintegral_comp hg2m,
      lintegral_prod _ hg1m.aemeasurable, lintegral_prod _ hg2m.aemeasurable]
    refine lintegral_congr (fun f => ?_)
    obtain ⟨W, hW, hWw⟩ := exists_rot n (wOf f)
    set r := Real.sqrt (nsq (wOf f)) with hr
    have hWH : Wᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact (unitary_conj_mul n hW).1
    have step1 : ∀ M, F (blk (f.1 : ℂ) (wOf f) M) = F (arrow f.1 r (Wᴴ * M * W)) := by
      intro M
      have := hI (dg Wᴴ) (dg_unitary hWH) (dg_e0 _) (blk (f.1 : ℂ) (wOf f) M)
      rw [← this, dg_conj_blk, hWw, Matrix.conjTranspose_conjTranspose]
      rfl
    simp only [hg1, hg2]
    simp_rw [step1]
    have step2 : ∫⁻ ξ', F (arrow f.1 r (Wᴴ * gueMat n ξ' * W)) ∂(gueMeasureV n s)
        = ∫⁻ ξ', F (arrow f.1 r (gueMat n ξ')) ∂(gueMeasureV n s) := by
      have hp := conjL_preserving n s hWH
      have hm : Measurable (fun ξ' => F (arrow f.1 r (gueMat n ξ'))) :=
        hF.comp (measurable_arrow.comp (measurable_const.prodMk
          (measurable_const.prodMk (measurable_gueMat n))))
      rw [← hp.lintegral_comp hm]
      congr 1; funext ξ'
      rw [gueMat_conjL, Matrix.conjTranspose_conjTranspose]
    rw [step2]
    exact coupling s n (fun M => F (arrow f.1 r M))
      (hF.comp (measurable_arrow.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
      (inv0_arrow hI f.1 r)

end Tri

end SP365

-- ----- GB -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_67
private theorem wm__gh_jkivilin_536f7510_67 : True := trivial

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section ChiTails

/-- `E exp(-λ X²) = (1 + 2λv)^{-1/2}` for `X ~ N(0, v)` and `1 + 2λv > 0`. -/
theorem gauss_exp_sq' {v : ℝ≥0} (hv : 0 < (v : ℝ)) {l : ℝ} (hl : 0 < 1 + 2 * l * v) :
    ∫ x, Real.exp (-l * x ^ 2) ∂(gaussianReal 0 v) = (Real.sqrt (1 + 2 * l * v))⁻¹ := by
  have hv0 : v ≠ 0 := by intro h; rw [h] at hv; simp at hv
  rw [integral_gaussianReal_eq_integral_smul hv0]
  have : ∀ x, gaussianPDFReal 0 v x • Real.exp (-l * x ^ 2)
      = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(l + 1 / (2 * v)) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [this]
  rw [integral_const_mul, integral_gaussian]
  have h1 : 0 < l + 1 / (2 * v) := by
    have : l + 1 / (2 * v) = (1 + 2 * l * v) / (2 * v) := by field_simp; ring
    rw [this]; positivity
  have h2 : 0 < 2 * Real.pi * v := by positivity
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 h2.le), ← Real.sqrt_inv]
  congr 1
  field_simp
  ring

/-- **Upper tail of a sum of squared Gaussians** (Chernoff): for `2m` independent `N(0, v)`
coordinates and `0 ≤ l`, `2lv < 1`: `P(Σ ≥ t) ≤ exp(-l t) (1 - 2 l v)^{-m}`. -/
theorem chi_upper (m : ℕ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) {l : ℝ} (hl : 0 ≤ l)
    (hlv : 2 * l * v < 1) (t : ℝ) :
    (Measure.pi fun _ : Fin m => (gaussianReal 0 v).prod (gaussianReal 0 v)).real
      {p | t ≤ ∑ j, ((p j).1 ^ 2 + (p j).2 ^ 2)}
      ≤ Real.exp (-l * t) * ((1 - 2 * l * v) ^ m)⁻¹ := by
  set μ := Measure.pi fun _ : Fin m => (gaussianReal 0 v).prod (gaussianReal 0 v) with hμ
  set X : (Fin m → ℝ × ℝ) → ℝ := fun p => ∑ j, ((p j).1 ^ 2 + (p j).2 ^ 2) with hX
  have hprod : ∀ p : Fin m → ℝ × ℝ, Real.exp (l * X p)
      = ∏ j, (Real.exp (-(-l) * (p j).1 ^ 2) * Real.exp (-(-l) * (p j).2 ^ 2)) := by
    intro p
    simp only [hX, neg_neg, ← Real.exp_add, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_); ring
  have hl' : 0 < 1 + 2 * (-l) * v := by linarith
  have hmgf : ∫ p, Real.exp (l * X p) ∂μ = ((1 - 2 * l * v) ^ m)⁻¹ := by
    simp_rw [hprod]
    rw [hμ, integral_fintype_prod_eq_prod (f := fun _ (q : ℝ × ℝ) =>
      Real.exp (-(-l) * q.1 ^ 2) * Real.exp (-(-l) * q.2 ^ 2))]
    simp_rw [integral_prod_mul (fun x : ℝ => Real.exp (-(-l) * x ^ 2))
      (fun y : ℝ => Real.exp (-(-l) * y ^ 2)), gauss_exp_sq' hv hl']
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow,
      ← mul_inv, Real.mul_self_sqrt hl'.le]
    congr 2; ring
  have hint : Integrable (fun p => Real.exp (l * X p)) μ := by
    apply Integrable.of_integral_ne_zero
    rw [hmgf]
    have : 0 < 1 - 2 * l * v := by linarith
    positivity
  have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := X) t hl hint
  refine h.trans (le_of_eq ?_)
  unfold mgf
  rw [hmgf]

theorem log_bound (u : ℝ) (hu : 0 < u) : -(u ^ 2 - 1 - 2 * Real.log u) ≤ -((u - 1) ^ 2) := by
  have := Real.log_le_sub_one_of_pos hu
  nlinarith

/-- **Two-sided deviation of the norm of a complex Gaussian vector** (Xiao's B2): for `m`
coordinates with real and imaginary parts `N(0, s/2)`, `P(|‖·‖ - √(ms)| > t) ≤ 2 exp(-t²/s)`. -/
theorem chi_dev (m : ℕ) {s : ℝ≥0} (hs : 0 < (s : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m => (gaussianReal 0 (s / 2)).prod (gaussianReal 0 (s / 2))).real
      {p | t < |Real.sqrt (∑ j, ((p j).1 ^ 2 + (p j).2 ^ 2)) - Real.sqrt (m * s)|}
      ≤ 2 * Real.exp (-(t ^ 2 / s)) := by
  set μ := Measure.pi fun _ : Fin m => (gaussianReal 0 (s / 2)).prod (gaussianReal 0 (s / 2))
    with hμ
  set Y : (Fin m → ℝ × ℝ) → ℝ := fun p => ∑ j, ((p j).1 ^ 2 + (p j).2 ^ 2) with hY
  have hY0 : ∀ p, 0 ≤ Y p := fun p => Finset.sum_nonneg (fun j _ => by positivity)
  have hv : 0 < ((s / 2 : ℝ≥0) : ℝ) := by simp only [NNReal.coe_div]; positivity
  have hv2 : ((s / 2 : ℝ≥0) : ℝ) = s / 2 := by simp
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : {p : Fin 0 → ℝ × ℝ | t < |Real.sqrt (∑ j, ((p j).1 ^ 2 + (p j).2 ^ 2))
        - Real.sqrt ((0 : ℕ) * s)|} = ∅ := by
      ext p; simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, CharP.cast_eq_zero,
        zero_mul, sub_zero, abs_zero, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact ht
    rw [this, measureReal_empty]; positivity
  have hms : 0 < (m : ℝ) * s := by positivity
  set c := Real.sqrt (m * s) with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 hms
  have hc2 : c ^ 2 = m * s := Real.sq_sqrt hms.le
  -- upper part
  have hup : μ.real {p | c + t < Real.sqrt (Y p)} ≤ Real.exp (-(t ^ 2 / s)) := by
    set u := 1 + t / c with hu
    have hu1 : 1 ≤ u := by simp only [hu]; have := div_nonneg ht hcpos.le; linarith
    have hu0 : 0 < u := by linarith
    set l : ℝ := (1 - 1 / u ^ 2) / s with hl
    have hl0 : 0 ≤ l := by
      simp only [hl]; apply div_nonneg _ hs.le
      have : 1 / u ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have hlv : 2 * l * ((s / 2 : ℝ≥0) : ℝ) < 1 := by
      rw [hv2, hl]
      have : 2 * ((1 - 1 / u ^ 2) / s) * (s / 2) = 1 - 1 / u ^ 2 := by field_simp
      rw [this]; have : 0 < 1 / u ^ 2 := by positivity
      linarith
    have hsub : {p | c + t < Real.sqrt (Y p)} ⊆ {p | (c + t) ^ 2 ≤ Y p} := by
      intro p hp
      simp only [Set.mem_setOf_eq] at hp ⊢
      have h0 : 0 ≤ c + t := by linarith
      calc (c + t) ^ 2 ≤ Real.sqrt (Y p) ^ 2 := by nlinarith
        _ = Y p := Real.sq_sqrt (hY0 p)
    have h := chi_upper m hv hl0 hlv ((c + t) ^ 2)
    refine (measureReal_mono hsub).trans (h.trans ?_)
    rw [hv2]
    have hct : c + t = c * u := by simp only [hu]; field_simp
    have e1 : 1 - 2 * l * (s / 2) = 1 / u ^ 2 := by simp only [hl]; field_simp; ring
    have e2 : -l * (c + t) ^ 2 = -(m * (u ^ 2 - 1)) := by
      rw [hct, mul_pow, hc2, hl]; field_simp
    rw [e1, e2, one_div, inv_pow, inv_inv, ← Real.exp_log (pow_pos (pow_pos hu0 2) m),
      ← Real.exp_add, Real.exp_le_exp, Real.log_pow, Real.log_pow]
    have hb := log_bound u hu0
    have htc : t = c * (u - 1) := by simp only [hu]; field_simp; ring
    have hts : t ^ 2 / s = m * (u - 1) ^ 2 := by
      rw [htc, mul_pow, hc2]; field_simp
    rw [hts]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hb hm0]
  -- lower part
  have hlow : μ.real {p | Real.sqrt (Y p) < c - t} ≤ Real.exp (-(t ^ 2 / s)) := by
    by_cases htc : c ≤ t
    · have : {p | Real.sqrt (Y p) < c - t} = ∅ := by
        ext p; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        linarith [Real.sqrt_nonneg (Y p)]
      rw [this, measureReal_empty]; positivity
    push_neg at htc
    set u := 1 - t / c with hu
    have hu0 : 0 < u := by
      simp only [hu]; rw [sub_pos, div_lt_one hcpos]; exact htc
    have hu1 : u ≤ 1 := by simp only [hu]; have := div_nonneg ht hcpos.le; linarith
    set l : ℝ := (1 / u ^ 2 - 1) / s with hl
    have hl0 : 0 ≤ l := by
      simp only [hl]; apply div_nonneg _ hs.le
      have : 1 ≤ 1 / u ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    have hsub : {p | Real.sqrt (Y p) < c - t} ⊆ {p | Y p ≤ (c - t) ^ 2} := by
      intro p hp
      simp only [Set.mem_setOf_eq] at hp ⊢
      have h0 : 0 ≤ Real.sqrt (Y p) := Real.sqrt_nonneg _
      calc Y p = Real.sqrt (Y p) ^ 2 := (Real.sq_sqrt (hY0 p)).symm
        _ ≤ (c - t) ^ 2 := by nlinarith
    have h := chi_lower m hv hl0 ((c - t) ^ 2)
    refine (measureReal_mono hsub).trans (h.trans ?_)
    rw [hv2]
    have hct : c - t = c * u := by simp only [hu]; field_simp
    have e1 : 1 + 2 * l * (s / 2) = 1 / u ^ 2 := by simp only [hl]; field_simp; ring
    have e2 : l * (c - t) ^ 2 = -(m * (u ^ 2 - 1)) := by
      rw [hct, mul_pow, hc2, hl]; field_simp; ring
    rw [e1, e2, one_div, inv_pow, inv_inv, ← Real.exp_log (pow_pos (pow_pos hu0 2) m),
      ← Real.exp_add, Real.exp_le_exp, Real.log_pow, Real.log_pow]
    have hb := log_bound u hu0
    have htc' : t = c * (1 - u) := by simp only [hu]; field_simp; ring
    have hts : t ^ 2 / s = m * (u - 1) ^ 2 := by
      rw [htc', mul_pow, hc2]; field_simp; ring
    rw [hts]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hb hm0]
  have hsub : {p | t < |Real.sqrt (∑ j, ((p j).1 ^ 2 + (p j).2 ^ 2)) - Real.sqrt (m * s)|}
      ⊆ {p | c + t < Real.sqrt (Y p)} ∪ {p | Real.sqrt (Y p) < c - t} := by
    intro p hp
    simp only [Set.mem_setOf_eq, Set.mem_union] at hp ⊢
    rcases lt_abs.1 hp with h | h
    · left; simp only [hY, hc]; linarith
    · right; simp only [hY, hc]; linarith
  calc _ ≤ μ.real ({p | c + t < Real.sqrt (Y p)} ∪ {p | Real.sqrt (Y p) < c - t}) :=
        measureReal_mono hsub
    _ ≤ μ.real {p | c + t < Real.sqrt (Y p)} + μ.real {p | Real.sqrt (Y p) < c - t} :=
        measureReal_union_le _ _
    _ ≤ _ := by linarith

end ChiTails

end SP365

-- ----- GC -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section GoodEvent

variable (s : ℝ≥0) (δ : ℝ)

/-- Corner and first-row norm within `δ` of `0` and `√(n s)`. -/
def goodF (n : ℕ) : Set (First n) :=
  {f | |f.1| ≤ δ ∧ |Real.sqrt (nsq (wOf f)) - Real.sqrt (n * s)| ≤ δ}

/-- Every corner and every row norm of the tridiagonal model within `δ` of `J`'s entries. -/
def GoodSet : (n : ℕ) → Set (Noise n)
  | 0 => Set.univ
  | n + 1 => splitL n ⁻¹' {p | p.1 ∈ goodF s δ n ∧ p.2 ∈ GoodSet n}

theorem measurableSet_goodF (n : ℕ) : MeasurableSet (goodF s δ n) := by
  have h1 : Measurable (fun f : First n => |f.1|) := continuous_abs.measurable.comp measurable_fst
  have h2 : Measurable (fun f : First n => |Real.sqrt (nsq (wOf f)) - Real.sqrt (n * s)|) := by
    have : Measurable (fun f : First n => nsq (wOf f)) := measurable_nsq.comp measurable_wOf
    exact continuous_abs.measurable.comp (this.sqrt.sub measurable_const)
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)

theorem measurableSet_GoodSet : ∀ n, MeasurableSet (GoodSet s δ n)
  | 0 => MeasurableSet.univ
  | n + 1 => by
    refine (splitL n).continuous.measurable ?_
    exact (measurable_fst (measurableSet_goodF s δ n)).inter
      (measurable_snd (measurableSet_GoodSet n))

theorem first_bad (hs : 0 < (s : ℝ)) (hδ : 0 ≤ δ) (n : ℕ) :
    (firstMeasure n s).real (goodF s δ n)ᶜ
      ≤ 2 * Real.exp (-(δ ^ 2 / (2 * s))) + 2 * Real.exp (-(δ ^ 2 / s)) := by
  set N := gaussianReal 0 s
  set P := Measure.pi fun _ : Fin n => (gaussianReal 0 (s / 2)).prod (gaussianReal 0 (s / 2))
  have hfm : firstMeasure n s = N.prod P := rfl
  have hsub : (goodF s δ n)ᶜ ⊆ ({x : ℝ | δ < |x|} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {q : Fin n → ℝ × ℝ | δ < |Real.sqrt (∑ j, ((q j).1 ^ 2 + (q j).2 ^ 2))
        - Real.sqrt (n * s)|}) := by
    intro f hf
    simp only [goodF, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le] at hf
    rcases hf with h | h
    · left; exact ⟨h, Set.mem_univ _⟩
    · right; refine ⟨Set.mem_univ _, ?_⟩
      simp only [Set.mem_setOf_eq]; rw [← nsq_wOf]; exact h
  have h1 : (N.prod P).real ({x : ℝ | δ < |x|} ×ˢ Set.univ) ≤ 2 * Real.exp (-(δ ^ 2 / (2 * s))) := by
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    refine (measureReal_mono (show {x : ℝ | δ < |x|} ⊆ {y | δ ≤ |y|} from
      fun x hx => by simp only [Set.mem_setOf_eq] at hx ⊢; exact le_of_lt hx)).trans
        (gauss_abs_tail hs hδ)
  have h2 : (N.prod P).real (Set.univ ×ˢ {q : Fin n → ℝ × ℝ |
      δ < |Real.sqrt (∑ j, ((q j).1 ^ 2 + (q j).2 ^ 2)) - Real.sqrt (n * s)|})
      ≤ 2 * Real.exp (-(δ ^ 2 / s)) := by
    rw [measureReal_prod_prod, probReal_univ, one_mul]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_68
    exact chi_dev n hs hδ
  rw [hfm]
  calc _ ≤ (N.prod P).real (({x : ℝ | δ < |x|} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q : Fin n → ℝ × ℝ |
        δ < |Real.sqrt (∑ j, ((q j).1 ^ 2 + (q j).2 ^ 2)) - Real.sqrt (n * s)|})) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- **G4. The tridiagonal model is close to `J` except on an exponentially small event.** -/
theorem good_prob (hs : 0 < (s : ℝ)) (hδ : 0 ≤ δ) : ∀ n : ℕ,
    (gueMeasureV n s).real (GoodSet s δ n)ᶜ
      ≤ n * (2 * Real.exp (-(δ ^ 2 / (2 * s))) + 2 * Real.exp (-(δ ^ 2 / s)))
  | 0 => by simp [GoodSet]
  | n + 1 => by
    set T : Set (First n × Noise n) := {p | p.1 ∈ goodF s δ n ∧ p.2 ∈ GoodSet s δ n} with hT
    have hTm : MeasurableSet T := (measurable_fst (measurableSet_goodF s δ n)).inter
      (measurable_snd (measurableSet_GoodSet s δ n))
    have hpre : (GoodSet s δ (n + 1))ᶜ = splitL n ⁻¹' Tᶜ := rfl
    have hmeas : (gueMeasureV (n + 1) s).real (GoodSet s δ (n + 1))ᶜ
        = ((firstMeasure n s).prod (gueMeasureV n s)).real Tᶜ := by
      rw [hpre, measureReal_def, measureReal_def,
        (splitL_preserving n s).measure_preimage hTm.compl.nullMeasurableSet]
    have hsub : Tᶜ ⊆ ((goodF s δ n)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (GoodSet s δ n)ᶜ) := by
      intro p hp
      simp only [hT, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or] at hp
      rcases hp with h | h
      · left; exact ⟨h, Set.mem_univ _⟩
      · right; exact ⟨Set.mem_univ _, h⟩
    have ih := good_prob hs hδ n
    rw [hmeas]
    calc _ ≤ ((firstMeasure n s).prod (gueMeasureV n s)).real
          (((goodF s δ n)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (GoodSet s δ n)ᶜ)) := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ = (firstMeasure n s).real (goodF s δ n)ᶜ + (gueMeasureV n s).real (GoodSet s δ n)ᶜ := by
          rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ,
            probReal_univ, mul_one, one_mul]
      _ ≤ _ := by
          have := first_bad s δ hs hδ n
          push_cast; nlinarith

end GoodEvent

section ArrowQf

variable {n : ℕ}

private theorem wm__gh_jkivilin_536f7510_68 : True := trivial

theorem nsq_succ (x : Fin (n + 1) → ℂ) : nsq x = ‖x 0‖ ^ 2 + nsq (fun i : Fin n => x i.succ) := by
  unfold nsq; rw [Fin.sum_univ_succ]

theorem e0v_dot_succ (x : Fin (n + 1) → ℂ) : e0v (n + 1) ⬝ᵥ x = x 0 := by
  unfold dotProduct; rw [Fin.sum_univ_succ]; simp [e0v, Fin.succ_ne_zero]

theorem norm_e0v_dot_le (x : Fin n → ℂ) : ‖e0v n ⬝ᵥ x‖ ^ 2 ≤ nsq x := by
  rcases n with _ | n
  · simp [dotProduct, nsq]
  · rw [e0v_dot_succ, nsq_succ]
    have : 0 ≤ nsq (fun i : Fin n => x i.succ) := by unfold nsq; positivity
    linarith

theorem star_e0v (i : Fin n) : star (e0v n i) = e0v n i := by
  unfold e0v; split_ifs <;> simp

theorem qf_arrow (a r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin (n + 1) → ℂ) :
    qf (arrow a r M) x = a * ‖x 0‖ ^ 2
      + 2 * r * (star (x 0) * (e0v n ⬝ᵥ fun i : Fin n => x i.succ)).re
      + qf M (fun i : Fin n => x i.succ) := by
  set y : Fin n → ℂ := fun i => x i.succ with hy
  set E := e0v n ⬝ᵥ y with hE
  have hmv0 : (arrow a r M *ᵥ x) 0 = (a : ℂ) * x 0 + (r : ℂ) * E := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, arrow, blk_zero_zero, blk_zero_succ,
      Pi.smul_apply, smul_eq_mul, star_mul', star_e0v, Complex.star_def, Complex.conj_ofReal]
    rw [hE, dotProduct, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_); simp only [hy]; ring
  have hmvs : ∀ i : Fin n, (arrow a r M *ᵥ x) i.succ = (r : ℂ) * e0v n i * x 0 + (M *ᵥ y) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, arrow, blk_succ_zero, blk_succ_succ,
      Pi.smul_apply, smul_eq_mul]
    rfl
  have hA : ∑ i : Fin n, star (y i) * ((r : ℂ) * e0v n i * x 0) = (r : ℂ) * x 0 * star E := by
    rw [hE, dotProduct, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_mul', star_e0v]; ring
  have hdot : star x ⬝ᵥ (arrow a r M *ᵥ x)
      = star (x 0) * ((a : ℂ) * x 0 + (r : ℂ) * E)
        + (r : ℂ) * x 0 * star E + star y ⬝ᵥ (M *ᵥ y) := by
    rw [dotProduct, Fin.sum_univ_succ, hmv0, ← hA]
    simp only [Pi.star_apply, hmvs, mul_add, Finset.sum_add_distrib]
    simp only [add_assoc]
    rfl
  unfold qf
  rw [hdot]
  simp only [Complex.add_re]
  have h0 : (star (x 0) * ((a : ℂ) * x 0)).re = a * ‖x 0‖ ^ 2 := by
    rw [mul_comm (a : ℂ), ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have h1 : ((r : ℂ) * x 0 * star E).re = r * (star (x 0) * E).re := by
    rw [mul_assoc, Complex.re_ofReal_mul]
    congr 1
    have : x 0 * star E = star (star (x 0) * E) := by rw [star_mul', star_star, mul_comm]
    rw [this, Complex.star_def, Complex.conj_re]
  rw [mul_add, Complex.add_re, h0, h1, mul_left_comm, Complex.re_ofReal_mul]
  ring

theorem abs_cross (r : ℝ) (z w : ℂ) : |2 * r * (star z * w).re| ≤ |r| * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : |(star z * w).re| ≤ ‖z‖ * ‖w‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
  rw [abs_mul, abs_mul, abs_two]
  have h2 : 2 * (‖z‖ * ‖w‖) ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  calc 2 * |r| * |(star z * w).re| ≤ |r| * (2 * (‖z‖ * ‖w‖)) := by
        have := abs_nonneg r; nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg r)

theorem arrow_sub (a r a' r' : ℝ) (M M' : Matrix (Fin n) (Fin n) ℂ) :
    arrow a r M - arrow a' r' M' = arrow (a - a') (r - r') (M - M') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [arrow, Pi.smul_apply, sub_mul, e0v] <;> split_ifs <;> simp

/-- Row-sum bound for arrows with small corner and arrow entry. -/
theorem qf_arrow_bound {a r α δ C : ℝ} {M : Matrix (Fin n) (Fin n) ℂ} (ha : |a| ≤ α)
    (hr : |r| ≤ δ) (hM : ∀ y, |qf M y| ≤ C * nsq y - δ * ‖e0v n ⬝ᵥ y‖ ^ 2)
    (x : Fin (n + 1) → ℂ) :
    |qf (arrow a r M) x| ≤ C * nsq x - (C - α - δ) * ‖e0v (n + 1) ⬝ᵥ x‖ ^ 2 := by
  rw [qf_arrow, nsq_succ, e0v_dot_succ]
  set y : Fin n → ℂ := fun i => x i.succ
  have h1 := abs_cross r (x 0) (e0v n ⬝ᵥ y)
  have h2 := hM y
  have h3 : |a * ‖x 0‖ ^ 2| ≤ α * ‖x 0‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x 0‖)]
    exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have h4 : |r| * (‖x 0‖ ^ 2 + ‖e0v n ⬝ᵥ y‖ ^ 2) ≤ δ * (‖x 0‖ ^ 2 + ‖e0v n ⬝ᵥ y‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hr (add_nonneg (sq_nonneg _) (sq_nonneg _))
  calc |a * ‖x 0‖ ^ 2 + 2 * r * (star (x 0) * (e0v n ⬝ᵥ y)).re + qf M y|
      ≤ |a * ‖x 0‖ ^ 2| + |2 * r * (star (x 0) * (e0v n ⬝ᵥ y)).re| + |qf M y| := abs_add_three _ _ _
    _ ≤ C * (‖x 0‖ ^ 2 + nsq y) - (C - α - δ) * ‖x 0‖ ^ 2 := by nlinarith

/-- The deterministic Jacobi matrix: zero diagonal, `√(k s)` next to the diagonal (trailing
blocks). With `s = 1/b` and size `b` this is `J` of Appendix B. -/
def Kmat (s : ℝ≥0) : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ
  | 0 => 0
  | n + 1 => arrow 0 (Real.sqrt (n * s)) (Kmat s n)

theorem Kmat_herm (s : ℝ≥0) : ∀ n, (Kmat s n).IsHermitian
  | 0 => by ext i; exact i.elim0
  | n + 1 => arrow_herm _ _ (Kmat_herm s n)

/-- **G3. Row sums of `T - J`** on the good event: `|x*(T - J)x| ≤ 3δ |x|²`. -/
theorem qf_tri_sub (s : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) : ∀ (n : ℕ) (ξ : Noise n),
    ξ ∈ GoodSet s δ n → ∀ x, |qf (tri n ξ - Kmat s n) x| ≤ 3 * δ * nsq x - δ * ‖e0v n ⬝ᵥ x‖ ^ 2
  | 0, ξ, _, x => by simp [nsq, dotProduct, qf]
  | n + 1, ξ, hξ, x => by
    obtain ⟨⟨ha, hr⟩, hg⟩ := hξ
    have ih := qf_tri_sub s hδ n _ hg
    rw [tri_succ, Kmat, arrow_sub]
    have ha' : |(splitL n ξ).1.1 - 0| ≤ δ := by rw [sub_zero]; exact ha
    have := qf_arrow_bound (C := 3 * δ) ha' hr ih x
    have e : 3 * δ - δ - δ = δ := by ring
    rwa [e] at this

/-- `|x* J x| ≤ 2 |x|²`. -/
theorem qf_Kmat (s : ℝ≥0) : ∀ (n : ℕ), (n : ℝ) * s ≤ 1 →
    ∀ x, |qf (Kmat s n) x| ≤ 2 * nsq x - 1 * ‖e0v n ⬝ᵥ x‖ ^ 2
  | 0, _, x => by simp [nsq, dotProduct, qf]
  | n + 1, hns, x => by
    have hns' : (n : ℝ) * s ≤ 1 := by
      have : (n : ℝ) * s ≤ ((n + 1 : ℕ) : ℝ) * s := by
        apply mul_le_mul_of_nonneg_right _ s.2; push_cast; linarith
      linarith
    have ih := qf_Kmat s n hns'
    have hr : |Real.sqrt (n * s)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sqrt_le_one]; exact hns'
    have := qf_arrow_bound (C := 2) (δ := 1) (α := 0) (a := 0) (by norm_num) hr ih x
    have e : (2 : ℝ) - 0 - 1 = 1 := by ring
    rw [e] at this
    exact this

end ArrowQf

section Compare

variable {n : ℕ}

/-- Weyl's inequality in both directions from a two-sided quadratic-form bound. -/
theorem ev_close {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {δ : ℝ} (h : ∀ x, |qf (A - B) x| ≤ δ * nsq x) (k : Fin (Fintype.card (Fin n))) :
    |ev n k A - ev n k B| ≤ δ := by
  rw [ev_of_herm hA, ev_of_herm hB, abs_le]
  have hsplit : ∀ x, qf A x = qf B x + qf (A - B) x := fun x => qf_sub A B x
  constructor
  · have := weyl_le hB hA (δ := δ) (fun x => by
      rw [hsplit x]; have := (abs_le.1 (h x)).1; linarith) k
    linarith
  · have := weyl_le hA hB (δ := δ) (fun x => by
      rw [hsplit x]; have := (abs_le.1 (h x)).2; linarith) k
    linarith

theorem ev_tri_close (s : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) {ξ : Noise n} (hξ : ξ ∈ GoodSet s δ n)
    (k : Fin (Fintype.card (Fin n))) : |ev n k (tri n ξ) - ev n k (Kmat s n)| ≤ 3 * δ := by
  refine ev_close (tri_herm n ξ) (Kmat_herm s n) (fun x => ?_) k
  have := qf_tri_sub s hδ n ξ hξ x
  have : 0 ≤ δ * ‖e0v n ⬝ᵥ x‖ ^ 2 := by positivity
  linarith

theorem ev_Kmat_le (s : ℝ≥0) (hn : 1 ≤ n) (hns : (n : ℝ) * s ≤ 1)
    (k : Fin (Fintype.card (Fin n))) : ev n k (Kmat s n) ≤ 2 := by
  have hK := Kmat_herm s n
  have h1 : ev n k (Kmat s n) ≤ ev n (k0 hn) (Kmat s n) := by
    have := ev_sub_nonneg n hn hK k; linarith
  have h2 : ev n (k0 hn) (Kmat s n) = qf (Kmat s n) (vtop hn hK) := by
    rw [ev_of_herm hK, qf_vtop]
  have h3 := qf_Kmat s n hns (vtop hn hK)
  rw [nsq_vtop] at h3
  have h4 : 0 ≤ ‖e0v n ⬝ᵥ vtop hn hK‖ ^ 2 := by positivity
  have := (abs_le.1 h3).2
  linarith

end Compare

end SP365

-- ----- GD -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section Hermite

open Polynomial

variable (s : ℝ≥0)

/-- Scaled Hermite polynomials: `q₀ = 1`, `q₁ = X`, `q_{n+2} = X q_{n+1} - (n+1) s q_n`. -/
def hq : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * hq (n + 1) - C (((n : ℝ) + 1) * s) * hq n

theorem hq_succ_succ (n : ℕ) :
    hq s (n + 2) = X * hq s (n + 1) - C (((n : ℝ) + 1) * s) * hq s n := rfl

/-- `q_{n+1}' = (n+1) q_n`. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_69
theorem hq_deriv : ∀ n : ℕ, derivative (hq s (n + 1)) = C ((n : ℝ) + 1) * hq s n
  | 0 => by simp [hq]
  | 1 => by
    rw [hq_succ_succ]
    simp only [hq, derivative_sub, derivative_mul, derivative_X, derivative_C, zero_mul, one_mul,
      mul_one, zero_add, sub_zero, Nat.cast_zero]
    rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num]
    rw [show (C (2 : ℝ) : ℝ[X]) = 1 + 1 by rw [← C_1, ← C_add]; norm_num]
    ring
  | n + 2 => by
    have h1 := hq_deriv (n + 1)
    have h0 := hq_deriv n
    rw [hq_succ_succ]
    rw [derivative_sub, derivative_mul, derivative_X, one_mul, derivative_mul, derivative_C,
      zero_mul, zero_add, h1, h0, hq_succ_succ s n]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, C_mul, C_add, C_1]
    have : (C (2 : ℝ) : ℝ[X]) = 1 + 1 := by rw [← C_1, ← C_add]; norm_num
    simp only [this]
    ring

/-- The Hermite equation: `s q_n'' = X q_n' - n q_n`. -/
theorem hq_ode : ∀ n : ℕ, C (s : ℝ) * derivative (derivative (hq s n))
    = X * derivative (hq s n) - C (n : ℝ) * hq s n
  | 0 => by simp [hq]
  | 1 => by simp [hq]
  | n + 2 => by
    rw [hq_deriv s (n + 1), derivative_mul, derivative_C, zero_mul, zero_add, hq_deriv s n,
      hq_succ_succ s n]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, C_mul, C_add, C_1]
    have : (C (2 : ℝ) : ℝ[X]) = 1 + 1 := by rw [← C_1, ← C_add]; norm_num
    simp only [this]
    ring

/-- `det [[x, ρ e₀*], [ρ e₀, M]] = x det M - ρ² det M'`. -/
theorem det_arrowR {R : Type*} [CommRing R] {m : ℕ} (B : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (x ρ : R) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (h00 : B 0 0 = x)
    (h0s : ∀ j : Fin (m + 1), B 0 j.succ = if (j : ℕ) = 0 then ρ else 0)
    (hs0 : ∀ i : Fin (m + 1), B i.succ 0 = if (i : ℕ) = 0 then ρ else 0)
    (hss : ∀ i j, B i.succ j.succ = M i j) :
    det B = x * det M - ρ * ρ * det (M.submatrix Fin.succ Fin.succ) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hz : ∀ j : Fin m, B 0 j.succ.succ = 0 := fun j => by rw [h0s]; simp
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hA : B.submatrix Fin.succ (Fin.succAbove 0) = M := by
    ext i j; simp [Fin.succAbove_zero, hss]
  have h01 : B 0 (Fin.succ 0) = ρ := by rw [h0s]; simp
  have hC : det (B.submatrix Fin.succ (Fin.succAbove (Fin.succ 0)))
      = ρ * det (M.submatrix Fin.succ Fin.succ) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hz' : ∀ i : Fin m, (B.submatrix Fin.succ (Fin.succAbove (Fin.succ 0))) i.succ 0 = 0 := by
      intro i
      simp only [Matrix.submatrix_apply, Fin.succ_succAbove_zero]
      rw [hs0]; simp
    simp only [hz', mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have h1 : (B.submatrix Fin.succ (Fin.succAbove (Fin.succ 0))) 0 0 = ρ := by
      simp only [Matrix.submatrix_apply, Fin.succ_succAbove_zero]
      rw [hs0]; simp
    have h2 : (B.submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0)
        Fin.succ = M.submatrix Fin.succ Fin.succ := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_succAbove_succ]
      rw [hss]
    rw [h1, h2]; simp
  rw [h00, h01, hA, hC]
  simp
  ring

/-- The characteristic polynomial of `J` is the scaled Hermite polynomial. -/
theorem charpoly_Kmat : ∀ n : ℕ, (Kmat s n).charpoly = (hq s n).map (algebraMap ℝ ℂ)
  | 0 => by
    rw [Matrix.charpoly, Matrix.det_isEmpty]; simp [hq]
  | 1 => by
    rw [Matrix.charpoly, Matrix.det_fin_one, charmatrix_apply_eq]
    simp [hq, Kmat, arrow]
  | m + 2 => by
    have h1 := charpoly_Kmat (m + 1)
    have h0 := charpoly_Kmat m
    set ρ : ℂ := ((Real.sqrt (((m + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ) with hρ
    have hss : ∀ {k : ℕ} (i j : Fin (k + 1)), charmatrix (Kmat s (k + 2)) i.succ j.succ
        = charmatrix (Kmat s (k + 1)) i j := by
      intro k i j
      simp only [charmatrix_apply, Matrix.diagonal_apply, Fin.succ_inj]
      simp only [Kmat, arrow, blk_succ_succ]
    have hss' : ∀ i j : Fin m, charmatrix (Kmat s (m + 1)) i.succ j.succ
        = charmatrix (Kmat s m) i j := by
      intro i j
      simp only [charmatrix_apply, Matrix.diagonal_apply, Fin.succ_inj]
      simp only [Kmat, arrow, blk_succ_succ]
    have hsub : (charmatrix (Kmat s (m + 1))).submatrix Fin.succ Fin.succ = charmatrix (Kmat s m) := by
      exact Matrix.ext fun i j => hss' i j
    have h00 : charmatrix (Kmat s (m + 2)) 0 0 = X := by
      rw [charmatrix_apply_eq]; simp [Kmat, arrow]
    have h0s : ∀ j : Fin (m + 1), charmatrix (Kmat s (m + 2)) 0 j.succ
        = if (j : ℕ) = 0 then -C ρ else 0 := by
      intro j
      rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero j).symm]
      simp only [Kmat, arrow, blk_zero_succ, Pi.smul_apply, smul_eq_mul, e0v, hρ]
      split_ifs <;> simp [Complex.conj_ofReal]
    have hs0 : ∀ i : Fin (m + 1), charmatrix (Kmat s (m + 2)) i.succ 0
        = if (i : ℕ) = 0 then -C ρ else 0 := by
      intro i
      rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero i)]
      simp only [Kmat, arrow, blk_succ_zero, Pi.smul_apply, smul_eq_mul, e0v, hρ]
      split_ifs <;> simp
    rw [Matrix.charpoly, det_arrowR _ X (-C ρ) _ h00 h0s hs0 (fun i j => hss i j), hsub,
      ← Matrix.charpoly, ← Matrix.charpoly, h1, h0, hq_succ_succ, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
    have hρ2 : -C ρ * -C ρ = C ((algebraMap ℝ ℂ) (((m : ℝ) + 1) * s)) := by
      rw [neg_mul_neg, ← C_mul, hρ, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      rw [Complex.coe_algebraMap]
      congr 1
      push_cast; ring
    rw [hρ2]

private theorem wm__gh_jkivilin_536f7510_69 : True := trivial

theorem evalD {ι : Type*} [DecidableEq ι] (S : Finset ι) (μ : ι → ℝ) (t : ℝ)
    (ht : ∀ i ∈ S, t - μ i ≠ 0) :
    eval t (derivative (∏ i ∈ S, (X - C (μ i))))
      = (∏ i ∈ S, (t - μ i)) * ∑ i ∈ S, 1 / (t - μ i) := by
  rw [derivative_prod_finset]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_finsetSum,
    eval_prod, eval_sub, eval_X, eval_C]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← Finset.prod_erase_mul S (fun j => t - μ j) hi, mul_assoc, mul_one_div_cancel (ht i hi),
    mul_one]

theorem evalD2 {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (t : ℝ)
    (ht : ∀ i, t - μ i ≠ 0) :
    eval t (derivative (derivative (∏ i, (X - C (μ i)))))
      = (∏ i, (t - μ i)) * ((∑ i, 1 / (t - μ i)) ^ 2 - ∑ i, (1 / (t - μ i)) ^ 2) := by
  rw [derivative_prod_finset]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  rw [derivative_sum, eval_finsetSum]
  have h : ∀ i ∈ (univ : Finset ι), eval t (derivative (∏ j ∈ univ.erase i, (X - C (μ j))))
      = (∏ j, (t - μ j)) * (1 / (t - μ i) * (∑ j, 1 / (t - μ j)) - (1 / (t - μ i)) ^ 2) := by
    intro i hi
    rw [evalD _ μ t (fun j _ => ht j), Finset.sum_erase_eq_sub hi,
      ← Finset.prod_erase_mul univ (fun j => t - μ j) hi]
    have := ht i
    field_simp
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

theorem hq_factor (n : ℕ) :
    hq s n = ∏ i, (X - C ((Kmat_herm s n).eigenvalues i)) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [← charpoly_Kmat, (Kmat_herm s n).charpoly_eq, Polynomial.map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
  rfl

/-- The Riccati identity `s (S₁² - S₂) = t S₁ - n` for the spectrum of `J`. -/
theorem riccati (n : ℕ) (t : ℝ) (ht : ∀ i, t - (Kmat_herm s n).eigenvalues i ≠ 0) :
    (s : ℝ) * ((∑ i, 1 / (t - (Kmat_herm s n).eigenvalues i)) ^ 2
        - ∑ i, (1 / (t - (Kmat_herm s n).eigenvalues i)) ^ 2)
      = t * (∑ i, 1 / (t - (Kmat_herm s n).eigenvalues i)) - n := by
  set μ := (Kmat_herm s n).eigenvalues
  have hode := congrArg (eval t) (hq_ode s n)
  simp only [eval_mul, eval_sub, eval_C, eval_X] at hode
  rw [hq_factor s n, evalD2 μ t ht, evalD univ μ t (fun i _ => ht i)] at hode
  simp only [eval_prod, eval_sub, eval_X, eval_C] at hode
  have hQ : (∏ i, (t - μ i)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => ht i)
  apply mul_left_cancel₀ hQ
  linear_combination hode

/-- **G6. Lower bound for the Stieltjes transform of `J` outside `[-2, 2]`.** -/
theorem S1_lower (n : ℕ) (hn : 1 ≤ n) (hns : (n : ℝ) * s = 1) (t : ℝ) (ht : 2 < t) :
    (n : ℝ) * (1 - Real.sqrt ((t - 2) + 1 / (n * (t - 2))))
      ≤ ∑ k : Fin (Fintype.card (Fin n)), 1 / (t - ev n k (Kmat s n)) := by
  have hK := Kmat_herm s n
  set μ := hK.eigenvalues with hμdef
  have hμ : ∀ i, μ i ≤ 2 := by
    intro i
    have h1 := ev_Kmat_le s hn hns.le ((eEnum n).symm i)
    rw [ev_of_herm hK, ← eigenvalues_eEnum hK, Equiv.apply_symm_apply] at h1
    exact h1
  have hsum : ∑ k : Fin (Fintype.card (Fin n)), 1 / (t - ev n k (Kmat s n))
      = ∑ i, 1 / (t - μ i) := by
    rw [← Equiv.sum_comp (eEnum n) (fun i => 1 / (t - μ i))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [ev_of_herm hK, hμdef, eigenvalues_eEnum hK]
  rw [hsum]
  have hpos : ∀ i, t - 2 ≤ t - μ i := fun i => by linarith [hμ i]
  have hpos' : ∀ i, 0 < t - μ i := fun i => by linarith [hμ i]
  have hric := riccati s n t (fun i => (hpos' i).ne')
  set S1 := ∑ i, 1 / (t - μ i) with hS1
  set S2 := ∑ i, (1 / (t - μ i)) ^ 2 with hS2
  have hS2le : S2 ≤ S1 / (t - 2) := by
    rw [hS1, Finset.sum_div]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 : 1 / (t - μ i) ≤ 1 / (t - 2) := one_div_le_one_div_of_le (by linarith) (hpos i)
    have h2 : 0 ≤ 1 / (t - μ i) := le_of_lt (one_div_pos.2 (hpos' i))
    calc (1 / (t - μ i)) ^ 2 = (1 / (t - μ i)) * (1 / (t - μ i)) := sq _
      _ ≤ (1 / (t - μ i)) * (1 / (t - 2)) := mul_le_mul_of_nonneg_left h1 h2
      _ = 1 / (t - μ i) / (t - 2) := by ring
  have hS1nn : 0 ≤ S1 := Finset.sum_nonneg (fun i _ => le_of_lt (one_div_pos.2 (hpos' i)))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht2 : 0 < t - 2 := by linarith
  set c := (t - 2) + 1 / (n * (t - 2)) with hc
  have hc0 : 0 ≤ c := by positivity
  set m := S1 / n with hm
  have hS1m : S1 = n * m := by rw [hm]; field_simp
  -- `m² - (2 + c) m + 1 ≤ 0`
  have hq : m ^ 2 - (2 + c) * m + 1 ≤ 0 := by
    have h1 : (s : ℝ) * S1 ^ 2 - t * S1 + n ≤ s * (S1 / (t - 2)) := by
      have := mul_le_mul_of_nonneg_left hS2le s.2
      nlinarith
    have hs' : (s : ℝ) = 1 / n := by field_simp; linarith
    rw [hs', hS1m] at h1
    have e : 1 / (n : ℝ) * (n * m) ^ 2 - t * (n * m) + n - 1 / n * (n * m / (t - 2))
        = n * (m ^ 2 - (2 + c) * m + 1) := by
      rw [hc]; field_simp; ring
    have : (n : ℝ) * (m ^ 2 - (2 + c) * m + 1) ≤ 0 := by rw [← e]; linarith
    by_contra hcon
    push_neg at hcon
    have := mul_pos hn0 hcon
    linarith
  rw [hS1m]
  apply mul_le_mul_of_nonneg_left _ hn0.le
  by_contra hcon
  push_neg at hcon
  set u := 1 - m with hu
  have hsq := Real.sq_sqrt hc0
  have hsc := Real.sqrt_nonneg c
  have hu1 : Real.sqrt c < u := by rw [hu]; linarith
  have hu0 : 0 < u := lt_of_le_of_lt hsc hu1
  have hq' : u ^ 2 + c * u - c ≤ 0 := by
    have : m = 1 - u := by rw [hu]; ring
    rw [this] at hq; nlinarith
  nlinarith [mul_nonneg hc0 hu0.le]

end Hermite

end SP365

-- ----- GE -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section Frob

variable (n : ℕ) (s : ℝ≥0)

theorem frob_single (i : Fin n) : frob n (Matrix.single i i (1 : ℂ)) = 1 := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_70
  unfold frob
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.single_apply, Ne.symm hj]
  · simp
  · intro j _ hj
    refine Finset.sum_eq_zero (fun k _ => ?_)
    simp [Matrix.single_apply, Ne.symm hj]
  · simp

private theorem wm__gh_jkivilin_536f7510_70 : True := trivial

theorem single_herm (i : Fin n) : (Matrix.single i i (1 : ℂ)).IsHermitian := by
  ext a c
  simp only [conjTranspose_apply, Matrix.single_apply]
  by_cases h1 : i = c <;> by_cases h2 : i = a <;> simp [h1, h2]

theorem entry_sq (i j : Fin n) :
    Integrable (fun ξ => ‖gueMat n ξ i j‖ ^ 2) (gueMeasureV n s) ∧
    ∫ ξ, ‖gueMat n ξ i j‖ ^ 2 ∂(gueMeasureV n s) = s := by
  by_cases hij : i = j
  · subst hij
    have he : (fun ξ => ‖gueMat n ξ i i‖ ^ 2) = fun ξ => reL n i i ξ ^ 2 := by
      funext ξ
      rw [reL_apply]
      have hh : star (gueMat n ξ i i) = gueMat n ξ i i := (gueMat_herm n ξ).apply i i
      have him : (gueMat n ξ i i).im = 0 := by
        have := congrArg Complex.im hh
        rw [Complex.star_def, Complex.conj_im] at this
        linarith
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
    rw [he]
    refine ⟨lin_sq_integrable n s _, ?_⟩
    rw [lin_sq_integral, reL, gueVarV_ellH n s (single_herm n i), frob_single, mul_one]
  · have hsingle : ∀ k : Fin n, nsq (Pi.single k (1 : ℂ) : Fin n → ℂ) = 1 := by
      intro k
      unfold nsq
      rw [Finset.sum_eq_single k (fun c _ hc => by simp [Pi.single_apply, hc]) (by simp)]
      simp
    have hu := hsingle i
    have hw := hsingle j
    have huw : star (Pi.single i (1 : ℂ) : Fin n → ℂ) ⬝ᵥ Pi.single j 1 = 0 := by
      simp [hij]
    have he : (fun ξ => ‖star (Pi.single i (1 : ℂ) : Fin n → ℂ) ⬝ᵥ
        (gueMat n ξ *ᵥ Pi.single j 1)‖ ^ 2) = fun ξ => ‖gueMat n ξ i j‖ ^ 2 := by
      funext ξ; simp
    have h := bilin_sq_integral s _ _ hu hw huw
    rw [he] at h; exact h

theorem frob_integral : ∫ ξ, frob n (gueMat n ξ) ∂(gueMeasureV n s) = n ^ 2 * s := by
  unfold frob
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (entry_sq n s i j).1))]
  rw [Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => (entry_sq n s i j).1))]
  simp only [(entry_sq n s _ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end Frob

section Transfer

variable {n : ℕ} (s : ℝ≥0)

theorem prob_transfer {E : Set (Matrix (Fin n) (Fin n) ℂ)} (hE : MeasurableSet E)
    (hI : ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ A, U * A * Uᴴ ∈ E ↔ A ∈ E) :
    gueMeasureV n s (gueMat n ⁻¹' E) = gueMeasureV n s (tri n ⁻¹' E) := by
  have h := coupling s n (E.indicator 1) (measurable_one.indicator hE)
    (fun U hU _ A => by
      by_cases hA : A ∈ E
      · rw [Set.indicator_of_mem hA, Set.indicator_of_mem ((hI U hU A).2 hA)]; rfl
      · rw [Set.indicator_of_notMem hA,
          Set.indicator_of_notMem (fun h => hA ((hI U hU A).1 h))])
  rw [← lintegral_indicator_one ((measurable_gueMat n) hE),
    ← lintegral_indicator_one ((measurable_tri n) hE)]
  convert h using 2
  · funext ξ; by_cases h : gueMat n ξ ∈ E <;> simp [Set.indicator, h]
  · funext ξ; by_cases h : tri n ξ ∈ E <;> simp [Set.indicator, h]

end Transfer

section Spectral

variable (n : ℕ)

def k1 (hn2 : 2 ≤ n) : Fin (Fintype.card (Fin n)) := ⟨1, by rw [Fintype.card_fin]; omega⟩

variable (hn : 1 ≤ n) (hn2 : 2 ≤ n)

/-- `1 / (λ₁ - λ₂ + ε)`. -/
def fGap (ε : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  1 / (ev n (k0 hn) A - ev n (k1 n hn2) A + ε)

/-- `∑_{k ≥ 3} 1 / (λ₁ - λ_k + ε)`. -/
def Rest (ε : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ k ∈ (univ.erase (k0 hn)).erase (k1 n hn2), 1 / (ev n (k0 hn) A - ev n k A + ε)

theorem k1_mem : k1 n hn2 ∈ univ.erase (k0 hn) := by
  rw [Finset.mem_erase]
  refine ⟨?_, Finset.mem_univ _⟩
  intro h
  have := congrArg Fin.val h
  simp [k1, k0] at this

theorem Reps_split (ε : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Reps n hn ε A = fGap n hn hn2 ε A + Rest n hn hn2 ε A := by
  unfold Reps fGap Rest
  exact (Finset.add_sum_erase _ (fun k => 1 / (ev n (k0 hn) A - ev n k A + ε))
    (k1_mem n hn hn2)).symm

theorem measurable_fGap (ε : ℝ) : Measurable (fGap n hn hn2 ε) := by
  unfold fGap
  exact measurable_const.div (((measurable_ev _).sub (measurable_ev _)).add measurable_const)

theorem measurable_Rest (ε : ℝ) : Measurable (Rest n hn hn2 ε) := by
  unfold Rest
  refine Finset.measurable_sum _ (fun k _ => ?_)
  exact measurable_const.div (((measurable_ev _).sub (measurable_ev _)).add measurable_const)

theorem fGap_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ fGap n hn hn2 ε A := by
  unfold fGap
  exact div_nonneg zero_le_one (by linarith [ev_sub_nonneg n hn hA (k1 n hn2)])

theorem Rest_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ Rest n hn hn2 ε A := by
  unfold Rest
  refine Finset.sum_nonneg (fun k _ => div_nonneg zero_le_one ?_)
  linarith [ev_sub_nonneg n hn hA k]

theorem fGap_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    fGap n hn hn2 ε A ≤ n / ε := by
  have := Reps_le n hn hA hε
  rw [Reps_split n hn hn2] at this
  linarith [Rest_nonneg n hn hn2 hA hε]

theorem Rest_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    Rest n hn hn2 ε A ≤ n / ε := by
  have := Reps_le n hn hA hε
  rw [Reps_split n hn hn2] at this
  linarith [fGap_nonneg n hn hn2 hA hε]

variable (s : ℝ≥0)

theorem fGap_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ => fGap n hn hn2 ε (gueMat n ξ)) (gueMeasureV n s) := by
  refine Integrable.of_bound ((measurable_fGap n hn hn2 ε).comp (measurable_gueMat n)).aestronglyMeasurable
    (n / ε) (Filter.Eventually.of_forall (fun ξ => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (fGap_nonneg n hn hn2 (gueMat_herm n ξ) hε)]
  exact fGap_le n hn hn2 (gueMat_herm n ξ) hε

theorem Rest_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ξ => Rest n hn hn2 ε (gueMat n ξ)) (gueMeasureV n s) := by
  refine Integrable.of_bound ((measurable_Rest n hn hn2 ε).comp (measurable_gueMat n)).aestronglyMeasurable
    (n / ε) (Filter.Eventually.of_forall (fun ξ => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (Rest_nonneg n hn hn2 (gueMat_herm n ξ) hε)]
  exact Rest_le n hn hn2 (gueMat_herm n ξ) hε

theorem ftop_bound {K L : ℝ} (hK : 0 < K) (hL : 0 ≤ L) :
    ∫ ξ, ftop n hn ξ ∂(gueMeasureV n s)
      ≤ L + n ^ 2 * s / (2 * K) + (K / 2) * (gueMeasureV n s).real {ξ | L < ftop n hn ξ} := by
  set μ := gueMeasureV n s
  set B := {ξ | L < ftop n hn ξ} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_ftop n hn)
  have hg : Integrable (fun ξ => L + frob n (gueMat n ξ) / (2 * K) + B.indicator (fun _ => K / 2) ξ) μ :=
    ((integrable_const L).add ((frob_integrable n s).div_const _)).add
      ((integrable_const (K / 2)).indicator hBm)
  have hpt : ∀ ξ, ftop n hn ξ ≤ L + frob n (gueMat n ξ) / (2 * K) + B.indicator (fun _ => K / 2) ξ := by
    intro ξ
    have hf0 : 0 ≤ frob n (gueMat n ξ) := frob_nonneg' n _
    have hq : 0 ≤ frob n (gueMat n ξ) / (2 * K) := div_nonneg hf0 (by linarith)
    by_cases hξ : ξ ∈ B
    · rw [Set.indicator_of_mem hξ]
      have h1 := abs_ftop_le n hn ξ
      have h2 : Real.sqrt (frob n (gueMat n ξ)) ≤ frob n (gueMat n ξ) / (2 * K) + K / 2 := by
        have e : frob n (gueMat n ξ) / (2 * K) + K / 2 - Real.sqrt (frob n (gueMat n ξ))
            = (Real.sqrt (frob n (gueMat n ξ)) - K) ^ 2 / (2 * K) := by
          rw [sub_sq, Real.sq_sqrt hf0]; field_simp; ring
        have : 0 ≤ (Real.sqrt (frob n (gueMat n ξ)) - K) ^ 2 / (2 * K) := by positivity
        linarith
      linarith [le_abs_self (ftop n hn ξ)]
    · rw [Set.indicator_of_notMem hξ]
      simp only [hB, Set.mem_setOf_eq, not_lt] at hξ
      linarith
  calc ∫ ξ, ftop n hn ξ ∂μ
      ≤ ∫ ξ, (L + frob n (gueMat n ξ) / (2 * K) + B.indicator (fun _ => K / 2) ξ) ∂μ :=
        integral_mono (integrable_ftop n hn s) hg hpt
    _ = L + n ^ 2 * s / (2 * K) + (K / 2) * μ.real B := by
        have i1 : Integrable (fun ξ => L + frob n (gueMat n ξ) / (2 * K)) μ :=
          (integrable_const L).add ((frob_integrable n s).div_const _)
        have i2 : Integrable (fun ξ => B.indicator (fun _ => K / 2) ξ) μ :=
          (integrable_const (K / 2)).indicator hBm
        have i3 : Integrable (fun ξ => frob n (gueMat n ξ) / (2 * K)) μ :=
          (frob_integrable n s).div_const _
        rw [integral_add i1 i2, integral_add (integrable_const L) i3,
          integral_const, integral_div, frob_integral, integral_indicator_const _ hBm]
        simp only [probReal_univ, one_smul, smul_eq_mul]
        ring

end Spectral

section Assembly

variable {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n) (s : ℝ≥0)

theorem top_bad (hns : (n : ℝ) * s ≤ 1) {η : ℝ} (hη : 0 < η) :
    (gueMeasureV n s).real {ξ | 2 + η < ftop n hn ξ}
      ≤ (gueMeasureV n s).real (GoodSet s (η / 3) n)ᶜ := by
  set E := {A : Matrix (Fin n) (Fin n) ℂ | 2 + η < ev n (k0 hn) A}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_ev _)
  have hI : ∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ A, U * A * Uᴴ ∈ E ↔ A ∈ E := by
    intro U hU A
    simp only [E, Set.mem_setOf_eq, ev_conj hU]
  have h := prob_transfer s hE hI
  have hsub : tri n ⁻¹' E ⊆ (GoodSet s (η / 3) n)ᶜ := by
    intro ξ hξ hg
    simp only [E, Set.mem_preimage, Set.mem_setOf_eq] at hξ
    have h1 := ev_tri_close s (by positivity) hg (k0 hn)
    have h2 := ev_Kmat_le s hn hns (k0 hn)
    have h3 := (abs_le.1 h1).2
    linarith
  calc (gueMeasureV n s).real {ξ | 2 + η < ftop n hn ξ}
      = (gueMeasureV n s).real (gueMat n ⁻¹' E) := rfl
    _ = (gueMeasureV n s).real (tri n ⁻¹' E) := by rw [measureReal_def, measureReal_def, h]
    _ ≤ _ := measureReal_mono hsub

theorem rest_good (hns : (n : ℝ) * s = 1) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) {ξ : Noise n}
    (hξ : ξ ∈ GoodSet s (η / 3) n) :
    n * (1 - Real.sqrt ((2 * η + ε) + 1 / (n * (2 * η + ε)))) - 2 / (2 * η + ε)
      ≤ Rest n hn hn2 ε (tri n ξ) := by
  set T := tri n ξ
  set J := Kmat s n
  set z := 2 + 2 * η + ε with hz
  have hT := tri_herm n ξ
  have hclose : ∀ k, |ev n k T - ev n k J| ≤ η := by
    intro k
    have := ev_tri_close s (by positivity) hξ k
    have e : 3 * (η / 3) = η := by ring
    rwa [e] at this
  have hJ : ∀ k, ev n k J ≤ 2 := fun k => ev_Kmat_le s hn hns.le k
  have htop : ev n (k0 hn) T ≤ 2 + η := by
    linarith [(abs_le.1 (hclose (k0 hn))).2, hJ (k0 hn)]
  have hterm : ∀ k, 1 / (z - ev n k J) ≤ 1 / (ev n (k0 hn) T - ev n k T + ε) := by
    intro k
    apply one_div_le_one_div_of_le
    · linarith [ev_sub_nonneg n hn hT k]
    · linarith [(abs_le.1 (hclose k)).1]
  have hz2 : ∀ k, 1 / (z - ev n k J) ≤ 1 / (2 * η + ε) := by
    intro k
    apply one_div_le_one_div_of_le (by positivity)
    linarith [hJ k]
  have hS := S1_lower s n hn hns z (by rw [hz]; linarith)
  have e2 : z - 2 = 2 * η + ε := by rw [hz]; ring
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_71
  rw [e2] at hS
  have hsplit : ∑ k ∈ (univ.erase (k0 hn)).erase (k1 n hn2), 1 / (z - ev n k J)
      = ∑ k, 1 / (z - ev n k J) - 1 / (z - ev n (k0 hn) J) - 1 / (z - ev n (k1 n hn2) J) := by
    rw [Finset.sum_erase_eq_sub (k1_mem n hn hn2), Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  have hmono : ∑ k ∈ (univ.erase (k0 hn)).erase (k1 n hn2), 1 / (z - ev n k J)
      ≤ Rest n hn hn2 ε T := Finset.sum_le_sum (fun k _ => hterm k)
  have h0 := hz2 (k0 hn)
  have h1 := hz2 (k1 n hn2)
  have e3 : 2 / (2 * η + ε) = 1 / (2 * η + ε) + 1 / (2 * η + ε) := by ring
  linarith

private theorem wm__gh_jkivilin_536f7510_71 : True := trivial

theorem rest_integral (hns : (n : ℝ) * s = 1) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    n * (1 - Real.sqrt ((2 * η + ε) + 1 / (n * (2 * η + ε)))) - 2 / (2 * η + ε)
        - n * (gueMeasureV n s).real (GoodSet s (η / 3) n)ᶜ
      ≤ ∫ ξ, Rest n hn hn2 ε (gueMat n ξ) ∂(gueMeasureV n s) := by
  set μ := gueMeasureV n s
  set X := n * (1 - Real.sqrt ((2 * η + ε) + 1 / (n * (2 * η + ε)))) - 2 / (2 * η + ε) with hX
  set G := GoodSet s (η / 3) n
  have hGm : MeasurableSet G := measurableSet_GoodSet s _ n
  have hP0 : 0 ≤ μ.real Gᶜ := measureReal_nonneg
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hInt := Rest_integrable n hn hn2 s hε
  have hI0 : 0 ≤ ∫ ξ, Rest n hn hn2 ε (gueMat n ξ) ∂μ :=
    integral_nonneg (fun ξ => Rest_nonneg n hn hn2 (gueMat_herm n ξ) hε)
  by_cases hX0 : X ≤ 0
  · have : 0 ≤ n * μ.real Gᶜ := mul_nonneg hn0 hP0
    linarith
  push_neg at hX0
  have hXn : X ≤ n := by
    have : 0 ≤ Real.sqrt ((2 * η + ε) + 1 / (n * (2 * η + ε))) := Real.sqrt_nonneg _
    have : 0 ≤ 2 / (2 * η + ε) := by positivity
    rw [hX]; nlinarith
  have hcoup := coupling s n (fun A => ENNReal.ofReal (Rest n hn hn2 ε A))
    (ENNReal.measurable_ofReal.comp (measurable_Rest n hn hn2 ε))
    (fun U hU _ A => by simp only [Rest, ev_conj hU])
  have hlow : ∫⁻ ξ, G.indicator (fun _ => ENNReal.ofReal X) ξ ∂μ
      ≤ ∫⁻ ξ, ENNReal.ofReal (Rest n hn hn2 ε (tri n ξ)) ∂μ := by
    refine lintegral_mono (fun ξ => ?_)
    by_cases hξ : ξ ∈ G
    · rw [Set.indicator_of_mem hξ]
      exact ENNReal.ofReal_le_ofReal (rest_good hn hn2 s hns hη hε hξ)
    · rw [Set.indicator_of_notMem hξ]; exact bot_le
  rw [lintegral_indicator_const hGm, ← hcoup,
    ← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall (fun ξ => Rest_nonneg n hn hn2 (gueMat_herm n ξ) hε)),
    ← ofReal_measureReal (measure_ne_top μ G), ← ENNReal.ofReal_mul hX0.le,
    ENNReal.ofReal_le_ofReal_iff hI0] at hlow
  have hc : μ.real G = 1 - μ.real Gᶜ := by
    rw [probReal_compl_eq_one_sub hGm]; ring
  rw [hc] at hlow
  nlinarith

theorem markov_gap {gap ε : ℝ} (hgap : 0 < gap) (hε : 0 < ε) :
    (gueMeasureV n s).real {ξ | ev n (k0 hn) (gueMat n ξ) - ev n (k1 n hn2) (gueMat n ξ) < gap}
      ≤ (gap + ε) * ∫ ξ, fGap n hn hn2 ε (gueMat n ξ) ∂(gueMeasureV n s) := by
  set μ := gueMeasureV n s
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ξ => fGap_nonneg n hn hn2 (gueMat_herm n ξ) hε))
    (fGap_integrable n hn hn2 s hε) (1 / (gap + ε))
  have hsub : {ξ | ev n (k0 hn) (gueMat n ξ) - ev n (k1 n hn2) (gueMat n ξ) < gap}
      ⊆ {ξ | 1 / (gap + ε) ≤ fGap n hn hn2 ε (gueMat n ξ)} := by
    intro ξ hξ
    simp only [Set.mem_setOf_eq] at hξ ⊢
    unfold fGap
    apply one_div_le_one_div_of_le
    · linarith [ev_sub_nonneg n hn (gueMat_herm n ξ) (k1 n hn2)]
    · linarith
  have hm := measureReal_mono (μ := μ) hsub
  have hge : 0 < gap + ε := by linarith
  have h2 : 1 / (gap + ε) * μ.real {ξ | ev n (k0 hn) (gueMat n ξ) - ev n (k1 n hn2) (gueMat n ξ) < gap}
      ≤ ∫ ξ, fGap n hn hn2 ε (gueMat n ξ) ∂μ :=
    le_trans (mul_le_mul_of_nonneg_left hm (by positivity)) h
  rw [one_div, inv_mul_le_iff₀ hge] at h2
  exact h2

/-- Explicit tail bound for the tridiagonal model with `s = 1/b`, `δ = η/3`. -/
def pBad (b : ℕ) (η : ℝ) : ℝ := b * (2 * Real.exp (-(b * η ^ 2 / 18)) + 2 * Real.exp (-(b * η ^ 2 / 9)))

/-- The explicit failure probability of the gap event. -/
def gapDelta (b : ℕ) (gap η : ℝ) : ℝ :=
  2 * gap * (3 * b * η / 4 + b * Real.sqrt ((2 * η + gap) + 1 / (b * (2 * η + gap)))
    + 2 / (2 * η + gap) + b * pBad b η + b ^ 2 * pBad b η / (4 * η))

theorem gap_core (hns : (n : ℝ) * s = 1) {gap η : ℝ} (hgap : 0 < gap) (hη : 0 < η) :
    (gueMeasureV n s).real {ξ | ev n (k0 hn) (gueMat n ξ) - ev n (k1 n hn2) (gueMat n ξ) < gap}
      ≤ 2 * gap * (3 * n * η / 4 + n * Real.sqrt ((2 * η + gap) + 1 / (n * (2 * η + gap)))
        + 2 / (2 * η + gap) + n * (gueMeasureV n s).real (GoodSet s (η / 3) n)ᶜ
        + n ^ 2 * (gueMeasureV n s).real (GoodSet s (η / 3) n)ᶜ / (4 * η)) := by
  set μ := gueMeasureV n s
  set Pg := μ.real (GoodSet s (η / 3) n)ᶜ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) < s := by
    have hne : (s : ℝ) ≠ 0 := by
      intro h; rw [h, mul_zero] at hns; norm_num at hns
    exact lt_of_le_of_ne s.2 (Ne.symm hne)
  have hsn : (s : ℝ) = 1 / n := by field_simp; linarith
  have hM := markov_gap hn hn2 s hgap hgap
  have hU := upper_estimate n hn s hs0 hgap
  have hsplit : ∫ ξ, Reps n hn gap (gueMat n ξ) ∂μ
      = ∫ ξ, fGap n hn hn2 gap (gueMat n ξ) ∂μ + ∫ ξ, Rest n hn hn2 gap (gueMat n ξ) ∂μ := by
    rw [← integral_add (fGap_integrable n hn hn2 s hgap) (Rest_integrable n hn hn2 s hgap)]
    congr 1; funext ξ; exact Reps_split n hn hn2 gap _
  have hK : (0 : ℝ) < n / η := by positivity
  have hF := ftop_bound n hn s hK (L := 2 + η) (by linarith)
  have hB := top_bad hn s hns.le hη
  have hR := rest_integral hn hn2 s hns hη hgap
  set Ef := ∫ ξ, fGap n hn hn2 gap (gueMat n ξ) ∂μ
  set Er := ∫ ξ, Rest n hn hn2 gap (gueMat n ξ) ∂μ
  set Et := ∫ ξ, ftop n hn ξ ∂μ
  set PB := μ.real {ξ | 2 + η < ftop n hn ξ}
  set c := Real.sqrt ((2 * η + gap) + 1 / (n * (2 * η + gap)))
  have e1 : (n : ℝ) ^ 2 * s / (2 * (n / η)) = η / 2 := by rw [hsn]; field_simp
  rw [e1] at hF
  have hPB : n / η / 2 * PB ≤ n / η / 2 * Pg := mul_le_mul_of_nonneg_left hB (by positivity)
  -- `E fGap ≤ (n/2) E ftop - E Rest`
  have hEf : Ef ≤ n / 2 * Et - Er := by
    rw [hsplit, hsn] at hU
    have : 2 * (1 / (n : ℝ)) * (Ef + Er) = (2 / n) * (Ef + Er) := by ring
    rw [this] at hU
    have h2 : Ef + Er ≤ n / 2 * Et := by
      calc Ef + Er = (n / 2) * ((2 / n) * (Ef + Er)) := by field_simp
        _ ≤ n / 2 * Et := mul_le_mul_of_nonneg_left hU (by positivity)
    linarith
  have hfin : Ef ≤ 3 * n * η / 4 + n * c + 2 / (2 * η + gap) + n * Pg + n ^ 2 * Pg / (4 * η) := by
    have h3 : n / 2 * Et ≤ n / 2 * (2 + η + η / 2 + n / η / 2 * Pg) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e4 : (n : ℝ) / 2 * (2 + η + η / 2 + n / η / 2 * Pg) = n + 3 * n * η / 4 + n ^ 2 * Pg / (4 * η) := by
      field_simp; ring
    linarith
  have hg2 : gap + gap = 2 * gap := by ring
  rw [hg2] at hM
  calc _ ≤ 2 * gap * Ef := hM
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin (by positivity)

end Assembly

end SP365

-- ----- GF -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

/-- **Part G. HypGap holds** with the explicit failure probability `gapDelta b gap η`, for every
`b ≥ 2`, `gap > 0` and `η > 0`. -/
theorem hypGap (b : ℕ) (hb : 2 ≤ b) {gap η : ℝ} (hgap : 0 < gap) (hη : 0 < η) :
    HypGap b hb gap (gapDelta b gap η) := by
  unfold HypGap
  have hn : 1 ≤ b := by omega
  set s : ℝ≥0 := (b : ℝ≥0)⁻¹ with hsdef
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hn
  have hsR : (s : ℝ) = 1 / b := by rw [hsdef, NNReal.coe_inv, NNReal.coe_natCast, one_div]
  have hns : (b : ℝ) * s = 1 := by rw [hsR]; field_simp
  have hs0 : (0 : ℝ) < s := by rw [hsR]; positivity
  set μ := gueMeasureV b s
  have hlaw : gueLaw b = μ.map (gueMat b) := by unfold gueLaw; rw [gueMeasure_eq]
  set T := {A : Matrix (Fin b) (Fin b) ℂ | ev b (k0 hn) A - ev b (k1 b hb) A < gap}
    ∪ {A | ¬ A.IsHermitian} with hT
  have hTm : MeasurableSet T :=
    (measurableSet_lt ((measurable_ev _).sub (measurable_ev _)) measurable_const).union
      (measurableSet_herm (b := b)).compl
  have hsub : {A | ¬ GapEv hb gap A} ⊆ T := by
    intro A hA
    by_cases hH : A.IsHermitian
    · left
      simp only [Set.mem_setOf_eq]
      rw [ev_of_herm hH, ev_of_herm hH]
      by_contra hc
      push_neg at hc
      exact hA ⟨hH, hc⟩
    · right; exact hH
  have hpre : gueMat b ⁻¹' T
      = {ξ | ev b (k0 hn) (gueMat b ξ) - ev b (k1 b hb) (gueMat b ξ) < gap} := by
    ext ξ; simp [hT, gueMat_herm b ξ]
  have hP := good_prob s (η / 3) hs0 (by positivity) b
  have e1 : (η / 3) ^ 2 / (2 * (s : ℝ)) = b * η ^ 2 / 18 := by rw [hsR]; field_simp; ring
  have e2 : (η / 3) ^ 2 / (s : ℝ) = b * η ^ 2 / 9 := by rw [hsR]; field_simp; ring
  rw [e1, e2] at hP
  have hP' : μ.real (GoodSet s (η / 3) b)ᶜ ≤ pBad b η := hP
  calc gueLaw b {A | ¬GapEv hb gap A} ≤ gueLaw b T := measure_mono hsub
    _ = μ (gueMat b ⁻¹' T) := by rw [hlaw, Measure.map_apply (measurable_gueMat b) hTm]
    _ = ENNReal.ofReal (μ.real (gueMat b ⁻¹' T)) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (gapDelta b gap η) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hpre]
        refine (gap_core hn hb s hns hgap hη).trans ?_
        unfold gapDelta
        gcongr

end SP365

-- ----- N1 -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section Numbers

theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le hx
  linarith [Real.add_one_le_exp x]

theorem pow_le_exp {y : ℝ} (hy : 0 < y) (k : ℕ) : y ^ k ≤ Real.exp (k * y) := by
  rw [← Real.exp_log (pow_pos hy k), Real.log_pow]
  apply Real.exp_le_exp.2
  have := Real.log_le_sub_one_of_pos hy
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- `y = b^(1/80)`; every parameter below is a power of `y`. -/
def yb (b : ℕ) : ℝ := (b : ℝ) ^ (((80 : ℕ) : ℝ)⁻¹)

theorem yb_pow (b : ℕ) : yb b ^ 80 = b :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg b) (by norm_num)

theorem yb_ge {b : ℕ} (hb : 100 ^ 80 ≤ b) : 100 ≤ yb b := by
  have h1 : ((100 : ℝ) ^ 80) ^ (((80 : ℕ) : ℝ)⁻¹) = 100 :=
    Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  rw [← h1]
  unfold yb
  apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb) (by positivity)

/-- `L` as a function of `y`. -/
def Ly (y : ℝ) : ℕ := ⌊y ^ 7 / (2 * 10 ^ 11)⌋₊

/-- The failure term `δF` of `GbNum` at `L = Ly y`, `gap = y^-63`, `mu = y^-71`, `β = π/(60q)`,
`h0 = 1/10`, `t0 = 1/100`. -/
def deltaFy (b q : ℕ) (y : ℝ) : ℝ :=
  (1 - Real.exp (-(1 / 10 : ℝ) ^ 2))
      + ((1 + 2 * b ^ 2 * (q - 1)) ^ (Ly y) : ℕ)
        * Real.exp (-((1 / 10 : ℝ) * Real.sin (q * (Real.pi / (60 * q)) / 2)) ^ 2
          / ((1 + 2 * (q : ℝ)) ^ 2 * ((24 / (1 / y ^ 63) + 8) * (1 / y ^ 71))))
      + Real.exp (-2 * b * (1 / 100 : ℝ) ^ 2)

theorem Ly_le (y : ℝ) (hy : 0 ≤ y) : (Ly y : ℝ) ≤ y ^ 7 / (2 * 10 ^ 11) :=
  Nat.floor_le (by positivity)

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_72
private theorem wm__gh_jkivilin_536f7510_72 : True := trivial

theorem exp_neg_one_ge : (7 / 20 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div]
  have h := Real.exp_one_lt_d9
  have : (1 : ℝ) / (20 / 7) ≤ 1 / Real.exp 1 :=
    one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith)
  calc (7 / 20 : ℝ) = 1 / (20 / 7) := by norm_num
    _ ≤ _ := this

theorem delocNum_gen {y : ℝ} (hy : 100 ≤ y) {b : ℕ} (hbY : (b : ℝ) = y ^ 80) :
    DelocNum b (Ly y) (1 / y ^ 71) (1 / (15 * y)) ⌈(b : ℝ) / 100⌉₊ 1 y (1 / 10) (1 / 200) := by
  have hy0 : 0 < y := by linarith
  have he := exp_neg_one_ge
  refine ⟨one_pos, hy0, by norm_num, ?_, by norm_num, by positivity, ?_, ?_⟩
  · rw [one_pow]; linarith
  · rw [one_pow, hbY]
    have hL := Ly_le y hy0.le
    have e : 1 / y ^ 71 * (1 * (Real.exp (-1) - 1 / 10) * y ^ 80) = (Real.exp (-1) - 1 / 10) * y ^ 9 := by
      field_simp
    rw [e]
    have hy9 : 0 ≤ y ^ 9 := by positivity
    calc 4 * (Ly y : ℝ) * y ^ 2 ≤ 4 * (y ^ 7 / (2 * 10 ^ 11)) * y ^ 2 := by gcongr
      _ = y ^ 9 / (5 * 10 ^ 10) := by ring
      _ ≤ (Real.exp (-1) - 1 / 10) * y ^ 9 := by
          rw [div_le_iff₀ (by norm_num)]; nlinarith
  · have e : 1 / (15 * y) * y = 1 / 15 := by field_simp
    rw [e]
    have h1 := Real.add_one_le_exp (-(1 / 15 : ℝ) ^ 2)
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hK : (b : ℝ) / 100 ≤ ⌈(b : ℝ) / 100⌉₊ := Nat.le_ceil _
    have : (1 - Real.exp (-(1 / 15 : ℝ) ^ 2) + 1 / 200) ≤ 1 / 100 := by nlinarith
    calc (1 - Real.exp (-(1 / 15 : ℝ) ^ 2) + 1 / 200) * b ≤ 1 / 100 * b :=
          mul_le_mul_of_nonneg_right this hb0
      _ = b / 100 := by ring
      _ ≤ _ := hK

theorem sin_lower (q : ℕ) (hq1 : 1 ≤ q) (hq3 : q ≤ 3) :
    (1 / 180 : ℝ) ≤ Real.sin (Real.pi / (60 * q) / 2) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq' : (q : ℝ) ≤ 3 := by exact_mod_cast hq3
  have hpi := Real.pi_pos
  have hx0 : 0 ≤ Real.pi / (60 * q) / 2 := by positivity
  have hx1 : Real.pi / (60 * q) / 2 ≤ Real.pi / 2 := by
    rw [div_le_div_iff_of_pos_right (by norm_num), div_le_iff₀ (by positivity)]
    nlinarith
  have h := Real.mul_le_sin hx0 hx1
  have e : 2 / Real.pi * (Real.pi / (60 * q) / 2) = 1 / (60 * q) := by field_simp
  rw [e] at h
  have : (1 / 180 : ℝ) ≤ 1 / (60 * q) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

theorem sin_lower' (q : ℕ) (hq1 : 1 ≤ q) :
    (1 / 60 : ℝ) ≤ Real.sin (q * (Real.pi / (60 * q)) / 2) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hpi := Real.pi_pos
  have e0 : (q : ℝ) * (Real.pi / (60 * q)) / 2 = Real.pi / 120 := by field_simp; ring
  rw [e0]
  have h := Real.mul_le_sin (x := Real.pi / 120) (by positivity) (by linarith)
  have e : 2 / Real.pi * (Real.pi / 120) = 1 / 60 := by field_simp; ring
  linarith

theorem gbNum_gen (q : ℕ) (hq2 : 2 ≤ q) (hq3 : q ≤ 3) {y : ℝ} (hy : 100 ≤ y) {b : ℕ}
    (hbY : (b : ℝ) = y ^ 80) :
    GbNum b q (Ly y) (1 / y ^ 63) (1 / y ^ 71) (1 / (15 * y)) ⌈(b : ℝ) / 100⌉₊ (Real.pi / (60 * q))
      (1 / 10) (1 / 100) (deltaFy b q y) := by
  have hy0 : 0 < y := by linarith
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hpi := Real.pi_pos
  have hy1 : 1 ≤ y := by linarith
  refine ⟨by positivity, ?_, by positivity, by positivity, by positivity, ?_, by norm_num,
    by norm_num, ?_, le_refl _⟩
  · rw [div_le_one (by positivity)]; exact one_le_pow₀ hy1
  · exact div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
  · have hs := sin_lower q (by omega) hq3
    set s2 := Real.sin (Real.pi / (60 * q) / 2) ^ 2 with hs2
    have hs2' : (1 / 32400 : ℝ) ≤ s2 := by
      rw [hs2]
      calc (1 / 32400 : ℝ) = (1 / 180) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hs 2
    have hs2p : 0 < s2 := by linarith
    have hqb : (q : ℝ) * (Real.pi / (60 * q)) / Real.pi = 1 / 60 := by field_simp
    rw [hqb]
    have hT : 2 * ((b : ℝ) * ((2 / (1 / y ^ 63)) * (12 * (1 / y ^ 71))) / ((1 / (15 * y)) ^ 2 * s2))
        = 10800 * b / (y ^ 6 * s2) := by
      field_simp; ring
    rw [hT]
    have hb0 : (0 : ℝ) < b := by rw [hbY]; positivity
    have hy6 : (10 : ℝ) ^ 12 ≤ y ^ 6 := by
      calc (10 : ℝ) ^ 12 = 100 ^ 6 := by norm_num
        _ ≤ y ^ 6 := pow_le_pow_left₀ (by norm_num) hy 6
    have hTb : 10800 * (b : ℝ) / (y ^ 6 * s2) ≤ b / 2000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2.16e7 : ℝ) ≤ y ^ 6 * s2 :=
        calc (2.16e7 : ℝ) ≤ 10 ^ 12 * (1 / 32400) := by norm_num
          _ ≤ y ^ 6 * s2 := mul_le_mul hy6 hs2' (by norm_num) (by positivity)
      calc 10800 * (b : ℝ) * 2000 = b * 2.16e7 := by ring
        _ ≤ b * (y ^ 6 * s2) := mul_le_mul_of_nonneg_left this hb0.le
    have hK : (⌈(b : ℝ) / 100⌉₊ : ℝ) < b / 100 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hL := Ly_le y hy0.le
    have hy73 : (10 : ℝ) ^ 5 ≤ y ^ 73 := by
      calc (10 : ℝ) ^ 5 ≤ 100 ^ 73 := by norm_num
        _ ≤ y ^ 73 := pow_le_pow_left₀ (by norm_num) hy 73
    have hy7 : y ^ 7 ≤ (b : ℝ) / 10 ^ 5 := by
      rw [hbY, le_div_iff₀ (by norm_num)]
      calc y ^ 7 * 10 ^ 5 ≤ y ^ 7 * y ^ 73 := by gcongr
        _ = y ^ 80 := by ring
    have h1 : (1 : ℝ) ≤ b / 10 ^ 5 := by
      have : (1 : ℝ) ≤ y ^ 7 := one_le_pow₀ hy1
      linarith
    have hLb : (Ly y : ℝ) ≤ b / 10 ^ 5 := by
      have : y ^ 7 / (2 * 10 ^ 11) ≤ y ^ 7 := by
        rw [div_le_iff₀ (by norm_num)]
        exact le_mul_of_one_le_right (pow_pos hy0 7).le (by norm_num)
      linarith
    linarith

end Numbers

end SP365

-- ----- N2 -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section Budget

theorem exp_le_inv' {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := exp_neg_le_inv hx

theorem normFail_le {b : ℕ} (hb : 1 ≤ b) : normFail b ≤ 2 / b := by
  unfold normFail
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h121 : (121 : ℝ) ≤ Real.exp 5 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (121 : ℝ) ≤ 2.7182818283 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h.le 5
  have hp : (121 : ℝ) ^ b ≤ Real.exp (b * 5) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) h121 b
  have h2 : (121 : ℝ) ^ b * Real.exp (-((92 / 25) ^ 2 * b / 2)) ≤ Real.exp (-(b : ℝ)) := by
    calc (121 : ℝ) ^ b * Real.exp (-((92 / 25) ^ 2 * b / 2))
        ≤ Real.exp (b * 5) * Real.exp (-((92 / 25) ^ 2 * b / 2)) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = Real.exp (b * 5 + -((92 / 25) ^ 2 * b / 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(b : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
  have h3 := exp_neg_le_inv hb0
  calc 2 * (121 : ℝ) ^ b * Real.exp (-((92 / 25) ^ 2 * b / 2))
      = 2 * ((121 : ℝ) ^ b * Real.exp (-((92 / 25) ^ 2 * b / 2))) := by ring
    _ ≤ 2 * (1 / b) := by gcongr; exact h2.trans h3
    _ = 2 / b := by ring

theorem topFail_le {b : ℕ} (hb : 2 ≤ b) : topFail b ≤ 2 / b + 80000 / b + 2500 / b := by
  unfold topFail
  have hb2' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have h1 := normFail_le (b := b) (by omega)
  have h2 : 4 * Real.exp (-((b : ℝ) / 20000)) ≤ 80000 / b := by
    have := exp_neg_le_inv (x := (b : ℝ) / 20000) (by positivity)
    calc 4 * Real.exp (-((b : ℝ) / 20000)) ≤ 4 * (1 / (b / 20000)) := by gcongr
      _ = 80000 / b := by field_simp; ring
  have he : Real.exp (1 / 10) ≤ 111 / 100 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 10) (by norm_num [abs_of_pos])
    have := (abs_le.1 h).2
    linarith
  have hr : Real.exp (1 / 10) * (9 / 10) ≤ Real.exp (-(1 / 1000)) := by
    have := Real.add_one_le_exp (-(1 / 1000 : ℝ))
    nlinarith
  have hpow : Real.exp ((b : ℝ) / 10) * (9 / 10) ^ (b - 2)
      = (Real.exp (1 / 10) * (9 / 10)) ^ b * (100 / 81) := by
    rw [pow_sub₀ _ (by norm_num) hb, mul_pow, ← Real.exp_nat_mul]
    have : (b : ℝ) / 10 = b * (1 / 10) := by ring
    rw [this]; field_simp; ring
  have h3 : (Real.exp (1 / 10) * (9 / 10)) ^ b ≤ 1000 / b := by
    calc (Real.exp (1 / 10) * (9 / 10)) ^ b ≤ Real.exp (-(1 / 1000)) ^ b :=
          pow_le_pow_left₀ (by positivity) hr b
      _ = Real.exp (-((b : ℝ) / 1000)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 1 / (b / 1000) := exp_neg_le_inv (by positivity)
      _ = 1000 / b := by field_simp
  have h4 : 2 * (Real.exp ((b : ℝ) / 10) * (9 / 10) ^ (b - 2)) ≤ 2500 / b := by
    rw [hpow]
    have : 2 * (1000 / (b : ℝ) * (100 / 81)) ≤ 2500 / b := by
      rw [show 2 * (1000 / (b : ℝ) * (100 / 81)) = (200000 / 81) / b by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hb0.le
    calc 2 * ((Real.exp (1 / 10) * (9 / 10)) ^ b * (100 / 81))
        ≤ 2 * (1000 / (b : ℝ) * (100 / 81)) := by gcongr
      _ ≤ _ := this
  linarith

theorem ypow_exp {y : ℝ} (hy : 100 ≤ y) : y ^ 216 * Real.exp (-(y ^ 4 / 18)) ≤ 1 := by
  have hy0 : 0 < y := by linarith
  have h1 := pow_le_exp hy0 216
  have h2 : y ^ 216 * Real.exp (-(y ^ 4 / 18)) ≤ Real.exp ((216 : ℕ) * y) * Real.exp (-(y ^ 4 / 18)) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  rw [← Real.exp_add] at h2
  have h3 : ((216 : ℕ) : ℝ) * y + -(y ^ 4 / 18) ≤ 0 := by
    have : (100 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy 3
    push_cast
    nlinarith
  calc _ ≤ _ := h2
    _ ≤ Real.exp 0 := Real.exp_le_exp.2 h3
    _ = 1 := Real.exp_zero

theorem gapDelta_le {y : ℝ} (hy : 100 ≤ y) {b : ℕ} (hbY : (b : ℝ) = y ^ 80) :
    gapDelta b (1 / y ^ 63) (1 / y ^ 38) ≤ 3 / (2 * y ^ 21) + 4 / y ^ 2 + 2 / y ^ 25 + 10 / y := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  unfold gapDelta pBad
  rw [hbY]
  set E := Real.exp (-(y ^ 4 / 18)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hb2 : y ^ 80 * (1 / y ^ 38) ^ 2 = y ^ 4 := by field_simp
  have hpB : y ^ 80 * (2 * Real.exp (-(y ^ 80 * (1 / y ^ 38) ^ 2 / 18))
      + 2 * Real.exp (-(y ^ 80 * (1 / y ^ 38) ^ 2 / 9))) ≤ 4 * y ^ 80 * E := by
    rw [hb2]
    have : Real.exp (-(y ^ 4 / 9)) ≤ E := Real.exp_le_exp.2 (by
      have : 0 ≤ y ^ 4 := by positivity
      linarith)
    have h80 : (0 : ℝ) ≤ y ^ 80 := by positivity
    calc y ^ 80 * (2 * E + 2 * Real.exp (-(y ^ 4 / 9))) ≤ y ^ 80 * (4 * E) :=
          mul_le_mul_of_nonneg_left (by linarith) h80
      _ = 4 * y ^ 80 * E := by ring
  set pB := y ^ 80 * (2 * Real.exp (-(y ^ 80 * (1 / y ^ 38) ^ 2 / 18))
      + 2 * Real.exp (-(y ^ 80 * (1 / y ^ 38) ^ 2 / 9)))
  have hpB0 : 0 ≤ pB := by positivity
  have hX : (2 * (1 / y ^ 38) + 1 / y ^ 63) + 1 / (y ^ 80 * (2 * (1 / y ^ 38) + 1 / y ^ 63))
      ≤ (2 / y ^ 19) ^ 2 := by
    have h1 : 1 / y ^ 63 ≤ 1 / y ^ 38 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hy1 (by norm_num))
    have h2 : 1 / (y ^ 80 * (2 * (1 / y ^ 38) + 1 / y ^ 63)) ≤ 1 / y ^ 38 := by
      apply one_div_le_one_div_of_le (by positivity)
      have : y ^ 80 * (2 * (1 / y ^ 38)) = 2 * y ^ 42 := by field_simp
      have h3 : y ^ 38 ≤ 2 * y ^ 42 := by
        have : y ^ 38 ≤ y ^ 42 := pow_le_pow_right₀ hy1 (by norm_num)
        nlinarith [pow_pos hy0 38]
      have h4 : 0 ≤ y ^ 80 * (1 / y ^ 63) := by positivity
      nlinarith
    have e : (2 / y ^ 19) ^ 2 = 4 * (1 / y ^ 38) := by field_simp; ring
    rw [e]; linarith
  have hS : Real.sqrt ((2 * (1 / y ^ 38) + 1 / y ^ 63) + 1 / (y ^ 80 * (2 * (1 / y ^ 38) + 1 / y ^ 63)))
      ≤ 2 / y ^ 19 := Real.sqrt_le_iff.2 ⟨by positivity, hX⟩
  have hI3 : 2 / (2 * (1 / y ^ 38) + 1 / y ^ 63) ≤ y ^ 38 := by
    rw [div_le_iff₀ (by positivity)]
    have : y ^ 38 * (2 * (1 / y ^ 38)) = 2 := by field_simp
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_73
    have : 0 ≤ y ^ 38 * (1 / y ^ 63) := by positivity
    nlinarith
  have hinner : 3 * y ^ 80 * (1 / y ^ 38) / 4
      + y ^ 80 * Real.sqrt ((2 * (1 / y ^ 38) + 1 / y ^ 63) + 1 / (y ^ 80 * (2 * (1 / y ^ 38) + 1 / y ^ 63)))
      + 2 / (2 * (1 / y ^ 38) + 1 / y ^ 63) + y ^ 80 * pB + (y ^ 80) ^ 2 * pB / (4 * (1 / y ^ 38))
      ≤ 3 * y ^ 42 / 4 + 2 * y ^ 61 + y ^ 38 + 4 * y ^ 160 * E + y ^ 278 * E := by
    have e1 : 3 * y ^ 80 * (1 / y ^ 38) / 4 = 3 * y ^ 42 / 4 := by field_simp
    have e2 : y ^ 80 * (2 / y ^ 19) = 2 * y ^ 61 := by field_simp
    have e5 : (y ^ 80) ^ 2 * pB / (4 * (1 / y ^ 38)) = y ^ 198 * pB / 4 := by field_simp
    have i2 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ y ^ 80)
    have i4 : y ^ 80 * pB ≤ y ^ 80 * (4 * y ^ 80 * E) := mul_le_mul_of_nonneg_left hpB (by positivity)
    have i5 : y ^ 198 * pB / 4 ≤ y ^ 198 * (4 * y ^ 80 * E) / 4 := by
      gcongr
    have f4 : y ^ 80 * (4 * y ^ 80 * E) = 4 * y ^ 160 * E := by ring
    have f5 : y ^ 198 * (4 * y ^ 80 * E) / 4 = y ^ 278 * E := by ring
    rw [e1, e5]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * (1 / y ^ 63))
  have hexp : 2 * (1 / y ^ 63) * (3 * y ^ 42 / 4 + 2 * y ^ 61 + y ^ 38 + 4 * y ^ 160 * E + y ^ 278 * E)
      = 3 / (2 * y ^ 21) + 4 / y ^ 2 + 2 / y ^ 25 + 8 * (y ^ 97 * E) + 2 * (y ^ 215 * E) := by
    field_simp; ring
  rw [hexp] at hmul
  have hk := ypow_exp hy
  have hk1 : y ^ 215 * E ≤ 1 / y := by
    rw [le_div_iff₀ hy0]
    calc y ^ 215 * E * y = y ^ 216 * E := by ring
      _ ≤ 1 := hk
  have hk2 : y ^ 97 * E ≤ 1 / y := by
    have : y ^ 97 ≤ y ^ 215 := pow_le_pow_right₀ hy1 (by norm_num)
    have := mul_le_mul_of_nonneg_right this hE0
    linarith
  have : 8 * (y ^ 97 * E) + 2 * (y ^ 215 * E) ≤ 10 / y := by
    have : 10 / y = 8 * (1 / y) + 2 * (1 / y) := by ring
    rw [this]; linarith
  linarith

private theorem wm__gh_jkivilin_536f7510_73 : True := trivial

theorem delocBound_le {y : ℝ} (hy : 100 ≤ y) {b : ℕ} (hbY : (b : ℝ) = y ^ 80) :
    delocBound b y (1 / 10) (1 / 200) ≤ 50 / b + 1 / y + 20000 / b := by
  unfold delocBound
  have hy0 : 0 < y := by linarith
  have hb0 : (0 : ℝ) < b := by rw [hbY]; positivity
  have h1 : Real.exp (-2 * b * (1 / 10 : ℝ) ^ 2) ≤ 50 / b := by
    have e : -2 * (b : ℝ) * (1 / 10) ^ 2 = -(b / 50) := by ring
    rw [e]
    calc _ ≤ 1 / ((b : ℝ) / 50) := exp_neg_le_inv (by positivity)
      _ = 50 / b := by field_simp
  have h3 : Real.exp (-2 * b * (1 / 200 : ℝ) ^ 2) ≤ 20000 / b := by
    have e : -2 * (b : ℝ) * (1 / 200) ^ 2 = -(b / 20000) := by ring
    rw [e]
    calc _ ≤ 1 / ((b : ℝ) / 20000) := exp_neg_le_inv (by positivity)
      _ = 20000 / b := by field_simp
  have h2 : (b : ℝ) * Real.exp (-y ^ 2) ≤ 1 / y := by
    rw [hbY, le_div_iff₀ hy0]
    have hp := pow_le_exp hy0 81
    have h4 : y ^ 81 * Real.exp (-y ^ 2) ≤ Real.exp ((81 : ℕ) * y) * Real.exp (-y ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    rw [← Real.exp_add] at h4
    have h5 : ((81 : ℕ) : ℝ) * y + -y ^ 2 ≤ 0 := by push_cast; nlinarith
    calc y ^ 80 * Real.exp (-y ^ 2) * y = y ^ 81 * Real.exp (-y ^ 2) := by ring
      _ ≤ _ := h4
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 h5
      _ = 1 := Real.exp_zero
  linarith

theorem natN_le (b q : ℕ) (hb1 : 1 ≤ b) (hq3 : q ≤ 3) : 1 + 2 * b ^ 2 * (q - 1) ≤ 5 * b ^ 2 := by
  have : q - 1 ≤ 2 := by omega
  have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ hb1
  nlinarith

theorem mid_bound (q : ℕ) (hq2 : 2 ≤ q) (hq3 : q ≤ 3) {y : ℝ} (hy : 100 ≤ y) (L : ℕ)
    (hL : (L : ℝ) ≤ y ^ 7 / (2 * 10 ^ 11)) (N : ℝ) (hcast : N ≤ Real.exp ((161 * L : ℕ) * y)) :
    N * Real.exp (-((1 / 10 : ℝ) * Real.sin (q * (Real.pi / (60 * q)) / 2)) ^ 2
        / ((1 + 2 * (q : ℝ)) ^ 2 * ((24 / (1 / y ^ 63) + 8) * (1 / y ^ 71))))
      ≤ 2 * 10 ^ 9 / y ^ 8 := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq' : (q : ℝ) ≤ 3 := by exact_mod_cast hq3
  have hS := sin_lower' q (by omega)
  generalize Real.sin (q * (Real.pi / (60 * q)) / 2) = S at hS ⊢
  have hnum : (1 / 360000 : ℝ) ≤ ((1 / 10 : ℝ) * S) ^ 2 := by
    calc (1 / 360000 : ℝ) = (1 / 600) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hden : (1 + 2 * (q : ℝ)) ^ 2 * ((24 / (1 / y ^ 63) + 8) * (1 / y ^ 71)) ≤ 1568 / y ^ 8 := by
    have e : (24 / (1 / y ^ 63) + 8) * (1 / y ^ 71) = (24 * y ^ 63 + 8) / y ^ 71 := by
      field_simp
    rw [e]
    have hq7 : (1 + 2 * (q : ℝ)) ^ 2 ≤ 49 := by
      calc (1 + 2 * (q : ℝ)) ^ 2 ≤ 7 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = 49 := by norm_num
    have hy63 : (1 : ℝ) ≤ y ^ 63 := one_le_pow₀ hy1
    have h2 : (24 * y ^ 63 + 8) / y ^ 71 ≤ 32 / y ^ 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : y ^ 71 = y ^ 63 * y ^ 8 := by ring
      rw [this]
      have h8 : 0 ≤ y ^ 8 := by positivity
      calc (24 * y ^ 63 + 8) * y ^ 8 ≤ (24 * y ^ 63 + 8 * y ^ 63) * y ^ 8 :=
            mul_le_mul_of_nonneg_right (by linarith) h8
        _ = 32 * (y ^ 63 * y ^ 8) := by ring
    calc (1 + 2 * (q : ℝ)) ^ 2 * ((24 * y ^ 63 + 8) / y ^ 71) ≤ 49 * (32 / y ^ 8) :=
          mul_le_mul hq7 h2 (by positivity) (by norm_num)
      _ = 1568 / y ^ 8 := by ring
  have hdpos : 0 < (1 + 2 * (q : ℝ)) ^ 2 * ((24 / (1 / y ^ 63) + 8) * (1 / y ^ 71)) := by positivity
  generalize (1 + 2 * (q : ℝ)) ^ 2 * ((24 / (1 / y ^ 63) + 8) * (1 / y ^ 71)) = D at hden hdpos ⊢
  have hA : y ^ 8 / 564480000 ≤ ((1 / 10 : ℝ) * S) ^ 2 / D := by
    apply (le_div_iff₀ hdpos).2
    calc y ^ 8 / 564480000 * D ≤ y ^ 8 / 564480000 * (1568 / y ^ 8) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = 1 / 360000 := by field_simp; norm_num
      _ ≤ _ := hnum
  have hLy : ((161 * L : ℕ) : ℝ) * y ≤ 161 * y ^ 8 / (2 * 10 ^ 11) := by
    push_cast
    calc 161 * (L : ℝ) * y ≤ 161 * (y ^ 7 / (2 * 10 ^ 11)) * y :=
          mul_le_mul_of_nonneg_right (by linarith) hy0.le
      _ = 161 * y ^ 8 / (2 * 10 ^ 11) := by ring
  have h1 := mul_le_mul_of_nonneg_right hcast (Real.exp_pos (-((1 / 10 : ℝ) * S) ^ 2 / D)).le
  rw [← Real.exp_add] at h1
  have h2 : ((161 * L : ℕ) : ℝ) * y + -((1 / 10 : ℝ) * S) ^ 2 / D ≤ -(y ^ 8 / (2 * 10 ^ 9)) := by
    rw [neg_div]
    have : 0 ≤ y ^ 8 := by positivity
    linarith
  calc _ ≤ _ := h1
    _ ≤ Real.exp (-(y ^ 8 / (2 * 10 ^ 9))) := Real.exp_le_exp.2 h2
    _ ≤ 1 / (y ^ 8 / (2 * 10 ^ 9)) := exp_neg_le_inv (by positivity)
    _ = 2 * 10 ^ 9 / y ^ 8 := by field_simp

theorem deltaFy_le (q : ℕ) (hq2 : 2 ≤ q) (hq3 : q ≤ 3) {y : ℝ} (hy : 100 ≤ y) {b : ℕ}
    (hbY : (b : ℝ) = y ^ 80) :
    deltaFy b q y ≤ 1 / 100 + 2 * 10 ^ 9 / y ^ 8 + 5000 / b := by
  unfold deltaFy
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hb0 : (0 : ℝ) < b := by rw [hbY]; positivity
  have hb1 : 1 ≤ b := by
    have : (1 : ℝ) ≤ b := by
      rw [hbY]; exact one_le_pow₀ hy1
    exact_mod_cast this
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq' : (q : ℝ) ≤ 3 := by exact_mod_cast hq3

  have t1 : 1 - Real.exp (-(1 / 10 : ℝ) ^ 2) ≤ 1 / 100 := by
    have := Real.add_one_le_exp (-(1 / 10 : ℝ) ^ 2)
    norm_num at this ⊢
    linarith

  have t3 : Real.exp (-2 * b * (1 / 100 : ℝ) ^ 2) ≤ 5000 / b := by
    have e : -2 * (b : ℝ) * (1 / 100) ^ 2 = -(b / 5000) := by ring
    rw [e]
    calc _ ≤ 1 / ((b : ℝ) / 5000) := exp_neg_le_inv (by positivity)
      _ = 5000 / b := by field_simp

  set L := Ly y
  have hN : 1 + 2 * b ^ 2 * (q - 1) ≤ 5 * b ^ 2 := natN_le b q hb1 hq3
  have hcast : (((1 + 2 * b ^ 2 * (q - 1)) ^ L : ℕ) : ℝ) ≤ Real.exp ((161 * L : ℕ) * y) := by
    have h1 : (((1 + 2 * b ^ 2 * (q - 1)) ^ L : ℕ) : ℝ) ≤ ((5 * b ^ 2) ^ L : ℕ) :=
      Nat.cast_le.2 (Nat.pow_le_pow_left hN L)
    have h2 : (((5 * b ^ 2) ^ L : ℕ) : ℝ) ≤ (y ^ 161) ^ L := by
      push_cast
      apply pow_le_pow_left₀ (by positivity)
      rw [hbY]
      have : (5 : ℝ) ≤ y := by linarith
      calc 5 * (y ^ 80) ^ 2 = 5 * y ^ 160 := by ring
        _ ≤ y * y ^ 160 := by gcongr
        _ = y ^ 161 := by ring
    rw [← pow_mul] at h2
    exact h1.trans (h2.trans (pow_le_exp hy0 _))
  have hmid := mid_bound q hq2 hq3 hy L (Ly_le y hy0.le) _ hcast
  linarith

/-- **N1. The budget of `gb_chain_F2` holds for the family.** -/
theorem budget_gen (q : ℕ) (hq2 : 2 ≤ q) (hq3 : q ≤ 3) {y : ℝ} (hy : 100 ≤ y) {b : ℕ}
    (hbY : (b : ℝ) = y ^ 80) :
    topFail b + normFail b + gapDelta b (1 / y ^ 63) (1 / y ^ 38) + delocBound b y (1 / 10) (1 / 200)
      + deltaFy b q y ≤ 1 / 2 := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hB : (10 : ℝ) ^ 10 ≤ b := by
    rw [hbY]
    calc (10 : ℝ) ^ 10 ≤ 100 ^ 80 := by norm_num
      _ ≤ y ^ 80 := pow_le_pow_left₀ (by norm_num) hy 80
  have hb2 : 2 ≤ b := by
    have : (2 : ℝ) ≤ b := le_trans (by norm_num) hB
    exact_mod_cast this
  have hb0 : (0 : ℝ) < b := by linarith
  have h1 := topFail_le hb2
  have h2 := normFail_le (b := b) (by omega)
  have h3 := gapDelta_le hy hbY
  have h4 := delocBound_le hy hbY
  have h5 := deltaFy_le q hq2 hq3 hy hbY
  have hinv : ∀ c : ℝ, 0 ≤ c → c / b ≤ c / 10 ^ 10 := fun c hc =>
    div_le_div_of_nonneg_left hc (by norm_num) hB
  have i1 := hinv 2 (by norm_num)
  have i2 := hinv 80000 (by norm_num)
  have i3 := hinv 2500 (by norm_num)
  have i4 := hinv 50 (by norm_num)
  have i5 := hinv 20000 (by norm_num)
  have i6 := hinv 5000 (by norm_num)
  have hyinv : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → 1 ≤ k → c / y ^ k ≤ c / 100 := by
    intro c k hc hk
    apply div_le_div_of_nonneg_left hc (by norm_num)
    calc (100 : ℝ) = 100 ^ 1 := by norm_num
      _ ≤ y ^ 1 := pow_le_pow_left₀ (by norm_num) hy 1
      _ ≤ y ^ k := pow_le_pow_right₀ hy1 hk
  have j1 : 3 / (2 * y ^ 21) ≤ 3 / 200 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have := hyinv 1 21 (by norm_num) (by norm_num)
    have h21 : (100 : ℝ) ≤ y ^ 21 := by
      calc (100 : ℝ) = 100 ^ 1 := by norm_num
        _ ≤ y ^ 1 := pow_le_pow_left₀ (by norm_num) hy 1
        _ ≤ y ^ 21 := pow_le_pow_right₀ hy1 (by norm_num)
    linarith
  have j2 := hyinv 4 2 (by norm_num) (by norm_num)
  have j3 := hyinv 2 25 (by norm_num) (by norm_num)
  have j4 : 10 / y ≤ 10 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy
  have j5 : 1 / y ≤ 1 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy
  have j6 : 2 * 10 ^ 9 / y ^ 8 ≤ 2 * 10 ^ 9 / 10 ^ 16 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    calc (10 : ℝ) ^ 16 = 100 ^ 8 := by norm_num
      _ ≤ y ^ 8 := pow_le_pow_left₀ (by norm_num) hy 8
  norm_num at i1 i2 i3 i4 i5 i6 j2 j3 j6
  linarith

end Budget

end SP365

-- ----- N3 -----
open Matrix Finset Complex MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

noncomputable section
namespace SP365
open SP360C SP360P SP361 SP364

section Unsat

open SP362

variable {ι : Type} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] (q : ℕ)
  [NeZero q] (o : SP362.Orient ι)

theorem sum_Bv (e : G.edgeSet) : ∑ v, Bv G q o v e = 0 := by
  have h1 : ∑ v, Bv G q o v = cob G q o (fun _ => 1) := by
    have : (fun _ : ι => (1 : ZMod q)) = ∑ v, Pi.single v 1 := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp365/lean/TseitinGb.lean · wm__gh_jkivilin_536f7510_74
    show _ = cobHom G q o (∑ v, Pi.single v 1)
    rw [map_sum]; rfl
  have h2 := congrFun h1 e
  rw [Finset.sum_apply] at h2
  rw [h2]
  clear h1 h2
  obtain ⟨e, hE⟩ := e
  revert hE
  induction e using Sym2.ind with
  | _ i j =>
    intro hE
    show cobVal q o (fun _ => 1) s(i, j) = 0
    simp [cobVal_mk]

/-- **Non-emptiness remark.** A Tseitin CNF whose total charge is non-zero is unsatisfiable: a
satisfying assignment picks one label per edge, the vertex clauses force `∑_{e ∋ v} B_{v,e} y_e = β_v`
at every vertex, and summing over `v` gives `0 = ∑ β`. -/
theorem tseitin_unsat (β : ι → ZMod q) (hβ : ∑ v, β v ≠ 0) (σ : TVar G q → Bool) :
    ¬ ∀ C ∈ tseitin G q o β, ∃ l ∈ C, σ l.1 = l.2 := by
  intro hσ
  have hpos : ∀ e, ∃ a, σ (e, a) = true := by
    intro e
    obtain ⟨l, hl, hv⟩ := hσ (edgePos G q e) (Or.inl ⟨e, rfl⟩)
    simp only [edgePos, Finset.mem_image, Finset.mem_univ, true_and] at hl
    obtain ⟨a, rfl⟩ := hl
    exact ⟨a, hv⟩
  choose y hy using hpos
  have hvert : ∀ v, ∑ e ∈ incE G v, Bv G q o v e * y e = β v := by
    intro v
    by_contra hne
    obtain ⟨l, hl, hv⟩ := hσ (vertexCl G q v y) (Or.inr (Or.inr ⟨v, y, hne, rfl⟩))
    simp only [vertexCl, Finset.mem_image] at hl
    obtain ⟨e, _, rfl⟩ := hl
    simp [hy e] at hv
  apply hβ
  calc ∑ v, β v = ∑ v, ∑ e ∈ incE G v, Bv G q o v e * y e :=
        Finset.sum_congr rfl (fun v _ => (hvert v).symm)
    _ = ∑ v, ∑ e, Bv G q o v e * y e := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ he
        rw [Bv_off G q o he, zero_mul]
    _ = ∑ e, (∑ v, Bv G q o v e) * y e := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun e _ => (Finset.sum_mul _ _ _).symm)
    _ = 0 := by simp [sum_Bv]

end Unsat

/-- The Tseitin CNF on `G_b` with a charge of non-zero total sum has no satisfying assignment. -/
theorem tseitin_Gb_unsat (q : ℕ) [NeZero q] (b : ℕ) (chg : Fin b × Fin b → ZMod q)
    (hchg : ∑ v, chg v ≠ 0) (σ : SP362.TVar (Gb b) q → Bool) :
    ¬ ∀ C ∈ SP362.tseitin (Gb b) q (SP362B.toO (lexOrient b)) chg, ∃ l ∈ C, σ l.1 = l.2 :=
  tseitin_unsat (Gb b) q _ chg hchg σ

private theorem wm__gh_jkivilin_536f7510_74 : True := trivial

theorem Lfam_eq (b : ℕ) : ⌊(b : ℝ) ^ ((7 : ℝ) / 80) / (2 * 10 ^ 11)⌋₊ = Ly (yb b) := by
  unfold Ly yb
  congr 2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg b)]
  norm_num

set_option maxRecDepth 10000 in
/-- **N2. Final theorem (no hypotheses but numbers).** For `q ∈ {2, 3}`, `p` prime not dividing `q`,
`b ≥ 10^160`, every charge, and every refutation of depth at most `d ≥ 1` and size `S` of the
Tseitin CNF mod `q` on `G_b` in the proof system of Section 2.2:
`⌊b^(7/80) / (2·10^11)⌋ < 100 (p+1) ((p-1) ⌈4 log(4S+4)⌉)^d`. -/
theorem tseitin_Gb_lower (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (b : ℕ) (hb : 10 ^ 160 ≤ b)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (chg : Fin b × Fin b → ZMod q) {Fr : Type}
    (R : SP363.Refutation p (SP362.tseitin (Gb b) q (SP362B.toO (lexOrient b)) chg) Fr)
    (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    ⌊(b : ℝ) ^ ((7 : ℝ) / 80) / (2 * 10 ^ 11)⌋₊
      < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have e100 : (100 : ℕ) ^ 80 = 10 ^ 160 := by rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_mul]
  have hb' : 100 ^ 80 ≤ b := by rw [e100]; exact hb
  have hy := yb_ge hb'
  have hbY : (b : ℝ) = yb b ^ 80 := (yb_pow b).symm
  have hb2 : 2 ≤ b :=
    le_trans (le_trans (by norm_num : 2 ≤ 10) (Nat.le_self_pow (by norm_num) 10)) hb
  have hy0 : 0 < yb b := lt_of_lt_of_le (by norm_num) hy
  have hgap : (0 : ℝ) < 1 / yb b ^ 63 := by positivity
  have hη : (0 : ℝ) < 1 / yb b ^ 38 := by positivity
  have hδG : 0 ≤ gapDelta b (1 / yb b ^ 63) (1 / yb b ^ 38) := by
    unfold gapDelta pBad; positivity
  rw [Lfam_eq]
  have hG := hypGap b hb2 hgap hη
  have hH := hypHaar b hb2
  have hD := delocNum_gen hy hbY
  have hN := gbNum_gen q hq2 hq3 hy hbY
  have hB := budget_gen q hq2 hq3 hy hbY
  exact gb_chain_F2 q hq2 hq3 b hb2 (Ly (yb b)) hG hH hD hN hδG hB p hpq chg R d hd hdepth

/-- Exact inversion of `L < 100 (p+1) ((p-1) ⌈4 log(4S+4)⌉)^d` for the size `S`. -/
theorem size_of_bound {L p d S : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (h : L < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * S + 4)⌉₊) ^ d) :
    Real.exp ((((L : ℝ) / (100 * (p + 1))) ^ ((d : ℝ)⁻¹) / (p - 1) - 1) / 4) < 4 * S + 4 := by
  set M := ⌈4 * Real.log (4 * (S : ℝ) + 4)⌉₊
  have hp1 : (1 : ℝ) ≤ p - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hR : (L : ℝ) < 100 * (p + 1) * (((p : ℝ) - 1) * M) ^ d := by
    have := (Nat.cast_lt (α := ℝ)).2 h
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at this
    exact this
  have hc : (0 : ℝ) < 100 * (p + 1) := by positivity
  have h1 : (L : ℝ) / (100 * (p + 1)) < (((p : ℝ) - 1) * M) ^ d := by
    rw [div_lt_iff₀ hc]; linarith
  have hM0 : (0 : ℝ) ≤ ((p : ℝ) - 1) * M := by positivity
  have hd0 : d ≠ 0 := by omega
  have h2 : ((L : ℝ) / (100 * (p + 1))) ^ ((d : ℝ)⁻¹) < ((p : ℝ) - 1) * M := by
    have := Real.rpow_lt_rpow (by positivity) h1 (by positivity : (0 : ℝ) < (d : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast hM0 hd0] at this
  have hlog0 : 0 ≤ 4 * Real.log (4 * (S : ℝ) + 4) := by
    have : (1 : ℝ) ≤ 4 * S + 4 := by have := Nat.cast_nonneg (α := ℝ) S; linarith
    have := Real.log_nonneg this
    linarith
  have h3 : (M : ℝ) < 4 * Real.log (4 * (S : ℝ) + 4) + 1 := Nat.ceil_lt_add_one hlog0
  have h4 : ((L : ℝ) / (100 * (p + 1))) ^ ((d : ℝ)⁻¹) / (p - 1) < M := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h5 : (((L : ℝ) / (100 * (p + 1))) ^ ((d : ℝ)⁻¹) / (p - 1) - 1) / 4
      < Real.log (4 * (S : ℝ) + 4) := by linarith
  have hpos : (0 : ℝ) < 4 * S + 4 := by positivity
  calc _ < Real.exp (Real.log (4 * (S : ℝ) + 4)) := Real.exp_lt_exp.2 h5
    _ = 4 * S + 4 := Real.exp_log hpos

/-- **N2, size form.** Under the hypotheses of `tseitin_Gb_lower`, with `L = ⌊b^(7/80)/(2·10^11)⌋`:
`4S + 4 > exp(((L / (100 (p+1)))^(1/d) / (p-1) - 1) / 4)`. -/
theorem tseitin_Gb_size (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (b : ℕ) (hb : 10 ^ 160 ≤ b)
    (p : ℕ) [hp : Fact p.Prime] (hpq : ¬ p ∣ q) (chg : Fin b × Fin b → ZMod q) {Fr : Type}
    (R : SP363.Refutation p (SP362.tseitin (Gb b) q (SP362B.toO (lexOrient b)) chg) Fr)
    (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    Real.exp (((((⌊(b : ℝ) ^ ((7 : ℝ) / 80) / (2 * 10 ^ 11)⌋₊ : ℕ) : ℝ) / (100 * (p + 1)))
        ^ ((d : ℝ)⁻¹) / (p - 1) - 1) / 4) < 4 * R.size + 4 :=
  size_of_bound hp.out.two_le hd (tseitin_Gb_lower q hq2 hq3 b hb p hpq chg R d hd hdepth)

end SP365

#print axioms SP365.weyl_le
#print axioms SP365.ev_lip
#print axioms SP365.measurable_ev
#print axioms SP365.ev_top_smul
#print axioms SP365.haar_kappa
#print axioms SP365.gueLaw_conj
#print axioms SP365.gaussC_unitary
#print axioms SP365.avg_haar
#print axioms SP365.projK_tendsto
#print axioms SP365.aemeasurable_topMod
#print axioms SP365.Ptop_conj
#print axioms SP365.gue_side
#print axioms SP365.gauss_side
#print axioms SP365.hypHaar_of_simple
#print axioms SP365.gueMeasureV_smul
#print axioms SP365.gueMeasureV_add
#print axioms SP365.second_diff
#print axioms SP365.bilin_sq_integral
#print axioms SP365.Seps_integral
#print axioms SP365.Dl_integral
#print axioms SP365.Gq_tendsto
#print axioms SP365.upper_estimate
#print axioms SP365.simple_ae
#print axioms SP365.hypHaar
#print axioms SP365.coupling
#print axioms SP365.chi_upper
#print axioms SP365.chi_dev
#print axioms SP365.good_prob
#print axioms SP365.qf_arrow
#print axioms SP365.qf_tri_sub
#print axioms SP365.qf_Kmat
#print axioms SP365.ev_close
#print axioms SP365.ev_tri_close
#print axioms SP365.ev_Kmat_le
#print axioms SP365.hq_deriv
#print axioms SP365.hq_ode
#print axioms SP365.det_arrowR
#print axioms SP365.charpoly_Kmat
#print axioms SP365.hq_factor
#print axioms SP365.riccati
#print axioms SP365.S1_lower
#print axioms SP365.frob_integral
#print axioms SP365.prob_transfer
#print axioms SP365.ftop_bound
#print axioms SP365.top_bad
#print axioms SP365.rest_good
#print axioms SP365.rest_integral
#print axioms SP365.markov_gap
#print axioms SP365.gap_core
#print axioms SP365.hypGap
#print axioms SP365.delocNum_gen
#print axioms SP365.gbNum_gen
#print axioms SP365.normFail_le
#print axioms SP365.topFail_le
#print axioms SP365.gapDelta_le
#print axioms SP365.delocBound_le
#print axioms SP365.mid_bound
#print axioms SP365.deltaFy_le
#print axioms SP365.budget_gen
#print axioms SP365.sum_Bv
#print axioms SP365.tseitin_unsat
#print axioms SP365.tseitin_Gb_unsat
#print axioms SP365.Lfam_eq
#print axioms SP365.tseitin_Gb_lower
#print axioms SP365.size_of_bound
#print axioms SP365.tseitin_Gb_size

-- End of pathfinding/sp365/lean/TseitinGb.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_536f7510
