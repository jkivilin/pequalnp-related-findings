import Mathlib

/-
  pathfinding/sp362/lean/TseitinLocalEvalQ2.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_ebd82a5a.
-/

/-!
# SP361: corollaries of Theorem A (q = 2)

Header added in 361. Everything from the line after this header block down to the line
`-- ===== END OF VERBATIM COPY OF 360 DecoderQ2.lean =====` is a verbatim copy of lines 2-1068
of side-project360_workdir/lean/DecoderQ2.lean (sha256
e9262969d91b7a080cf4bdb2f5ab0ec2a410d2b6a3ddf26fd3d175f1464c37de), unchanged. The new material of
project 361 (edge labelings over Z/2, the counting form of Corollary A's premise) is below that
line.
-/

/-!
# SP360, file 1: Lemma 0 of project 352 (real symmetric case)

A deletion-robust maximiser of the quadratic form of a perturbed matrix is close to the top
eigenvector of the unperturbed one. Spectral facts enter only as explicit hypotheses:
`hv` (top eigenvector), `hgap` (the form is at most `lam1 t + lam2 (|x|^2 - t)`), `hlow`
(the form is at least `-Delta |x|^2`). Nothing here is about random matrices.
-/

open Matrix Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SP360

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The quadratic form `x^T A x`. -/
def qf (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ A.mulVec x

/-- `w` with the coordinates in `J` set to zero. -/
def del (J : Finset ι) (w : ι → ℝ) : ι → ℝ := fun i => if i ∈ J then 0 else w i

/-- `w` restricted to the coordinates in `J`. -/
def keep (J : Finset ι) (w : ι → ℝ) : ι → ℝ := fun i => if i ∈ J then w i else 0

/-- The squared mass of `w` on `J`. -/
def mass (J : Finset ι) (w : ι → ℝ) : ℝ := ∑ i ∈ J, w i ^ 2

/-- The sets of at most `M` coordinates. -/
def small (M : ℕ) : Finset (Finset ι) := (univ : Finset ι).powerset.filter (fun J => J.card ≤ M)

theorem small_nonempty (M : ℕ) : (small (ι := ι) M).Nonempty :=
  ⟨∅, by simp [small]⟩

theorem mem_small {M : ℕ} {J : Finset ι} : J ∈ small M ↔ J.card ≤ M := by simp [small]

/-- `Phi_A(w)`: the least value of the form after deleting at most `M` coordinates. -/
def Phi (M : ℕ) (A : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  (small M).inf' (small_nonempty M) (fun J => qf A (del J w))

theorem Phi_le {M : ℕ} (A : Matrix ι ι ℝ) (w : ι → ℝ) {J : Finset ι} (hJ : J.card ≤ M) :
    Phi M A w ≤ qf A (del J w) :=
  Finset.inf'_le _ (mem_small.2 hJ)

theorem le_Phi {M : ℕ} (A : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ)
    (h : ∀ J : Finset ι, J.card ≤ M → c ≤ qf A (del J w)) : c ≤ Phi M A w := by
  unfold Phi
  rw [Finset.le_inf'_iff]
  intro J hJ
  exact h J (mem_small.1 hJ)

/-- A unit maximiser of `Phi`. -/
def IsMaximiser (M : ℕ) (A : Matrix ι ι ℝ) (w : ι → ℝ) : Prop :=
  w ⬝ᵥ w = 1 ∧ ∀ u : ι → ℝ, u ⬝ᵥ u = 1 → Phi M A u ≤ Phi M A w

/-! ### Elementary identities -/

theorem del_add_keep (J : Finset ι) (w : ι → ℝ) : del J w + keep J w = w := by
  funext i
  by_cases h : i ∈ J <;> simp [del, keep, h]

theorem del_eq_sub (J : Finset ι) (w : ι → ℝ) : del J w = w - keep J w := by
  funext i
  by_cases h : i ∈ J <;> simp [del, keep, h]

theorem del_neg (J : Finset ι) (w : ι → ℝ) : del J (-w) = -del J w := by
  funext i
  by_cases h : i ∈ J <;> simp [del, h]

theorem del_smul (J : Finset ι) (c : ℝ) (w : ι → ℝ) : del J (c • w) = c • del J w := by
  funext i
  by_cases h : i ∈ J <;> simp [del, h]

theorem del_del (I J : Finset ι) (w : ι → ℝ) : del J (del I w) = del (I ∪ J) w := by
  funext i
  by_cases h1 : i ∈ I <;> by_cases h2 : i ∈ J <;> simp [del, h1, h2]

theorem keep_dot (J : Finset ι) (w u : ι → ℝ) : keep J w ⬝ᵥ u = ∑ i ∈ J, w i * u i := by
  unfold dotProduct keep
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ J)]
  have h1 : ∑ i ∈ univ.filter (fun i => i ∈ J), (if i ∈ J then w i else 0) * u i
      = ∑ i ∈ J, w i * u i := by
    have : univ.filter (fun i => i ∈ J) = J := by ext i; simp
    rw [this]
    exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  have h2 : ∑ i ∈ univ.filter (fun i => ¬ i ∈ J), (if i ∈ J then w i else 0) * u i = 0 :=
    Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_filter.1 hi).2])
  rw [h1, h2, add_zero]

theorem keep_dot_self (J : Finset ι) (w : ι → ℝ) : keep J w ⬝ᵥ w = mass J w := by
  rw [keep_dot]; unfold mass
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem keep_dot_keep (J : Finset ι) (w : ι → ℝ) : keep J w ⬝ᵥ keep J w = mass J w := by
  rw [keep_dot]; unfold mass
  exact Finset.sum_congr rfl (fun i hi => by simp [keep, hi]; ring)

theorem mass_nonneg (J : Finset ι) (w : ι → ℝ) : 0 ≤ mass J w :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem dot_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

theorem del_dot_del (J : Finset ι) (w : ι → ℝ) : del J w ⬝ᵥ del J w = w ⬝ᵥ w - mass J w := by
  rw [del_eq_sub]
  simp only [sub_dotProduct, dotProduct_sub]
  rw [keep_dot_self, keep_dot_keep, dotProduct_comm w (keep J w), keep_dot_self]
  ring

theorem dot_del_right (J : Finset ι) (v w : ι → ℝ) : v ⬝ᵥ del J w = v ⬝ᵥ w - keep J v ⬝ᵥ w := by
  unfold dotProduct del keep
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : i ∈ J <;> simp [h]

theorem qf_neg (A : Matrix ι ι ℝ) (x : ι → ℝ) : qf A (-x) = qf A x := by
  simp [qf, mulVec_neg]

theorem qf_smul (A : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) : qf A (c • x) = c ^ 2 * qf A x := by
  simp [qf, mulVec_smul]; ring

theorem bil_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ A.mulVec y = y ⬝ᵥ A.mulVec x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

theorem qf_sub {A : Matrix ι ι ℝ} (hA : A.IsSymm) (v y : ι → ℝ) :
    qf A (v - y) = qf A v - 2 * (y ⬝ᵥ A.mulVec v) + qf A y := by
  unfold qf
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [bil_symm hA v y]
  ring

/-- If `A'` and `A` agree off `I × I` and `x` vanishes on `I`, the two forms agree on `x`. -/
theorem qf_agree {A A' : Matrix ι ι ℝ} {I : Finset ι}
    (hAA : ∀ i j, ¬ (i ∈ I ∧ j ∈ I) → A' i j = A i j) {x : ι → ℝ} (hx : ∀ i ∈ I, x i = 0) :
    qf A' x = qf A x := by
  unfold qf dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ I
  · simp [hx i hi]
  · congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show A' i j * x j = A i j * x j
    rw [hAA i j (fun h => hi h.1)]

theorem del_vanish (J : Finset ι) (w : ι → ℝ) : ∀ i ∈ J, del J w i = 0 := by
  intro i hi; simp [del, hi]

theorem Phi_neg (M : ℕ) (A : Matrix ι ι ℝ) (w : ι → ℝ) : Phi M A (-w) = Phi M A w := by
  unfold Phi
  congr 1
  funext J
  rw [del_neg, qf_neg]

/-! ### Step 1: the candidate -/

/-- Deleting at most `4L` coordinates from the top eigenvector costs at most `E0`. -/
theorem step1_del {A : Matrix ι ι ℝ} (hA : A.IsSymm) {v : ι → ℝ} {lam1 Delta mu : ℝ}
    (hv1 : v ⬝ᵥ v = 1) (hv : A.mulVec v = lam1 • v) (hlam : 0 < lam1) (hD : 0 ≤ Delta)
    (hlow : ∀ x : ι → ℝ, -Delta * (x ⬝ᵥ x) ≤ qf A x)
    (K : Finset ι) (hK : mass K v ≤ mu) :
    lam1 - (2 * lam1 + Delta) * mu ≤ qf A (del K v) := by
  rw [del_eq_sub, qf_sub hA]
  have h1 : qf A v = lam1 := by
    unfold qf; rw [hv, dotProduct_smul, hv1]; simp
  have h2 : keep K v ⬝ᵥ A.mulVec v = lam1 * mass K v := by
    rw [hv, dotProduct_smul, keep_dot_self]; simp
  have h3 := hlow (keep K v)
  rw [keep_dot_keep] at h3
  have hm := mass_nonneg K v
  rw [h1, h2]
  nlinarith

/-- **Lemma 0 (real symmetric case).** See `THEOREMS.md` of project 352, Section 0.
`a = mass I w`, `x = del I (ω w)`, `t = (v ⬝ x)^2`, `b = x ⬝ x - t`. -/
theorem lemma0 {A A' : Matrix ι ι ℝ} (hA : A.IsSymm) {v : ι → ℝ} {lam1 lam2 Delta mu : ℝ} {L : ℕ}
    (hv1 : v ⬝ᵥ v = 1) (hv : A.mulVec v = lam1 • v) (hlam : 0 < lam1) (hD : 0 ≤ Delta)
    (hlow : ∀ x : ι → ℝ, -Delta * (x ⬝ᵥ x) ≤ qf A x)
    (hgap : ∀ x : ι → ℝ, qf A x ≤ lam1 * (v ⬝ᵥ x) ^ 2 + lam2 * (x ⬝ᵥ x - (v ⬝ᵥ x) ^ 2))
    (hmu : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    (hE : (2 * lam1 + Delta) * mu < lam1)
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, ¬ (i ∈ I ∧ j ∈ I) → A' i j = A i j)
    {w : ι → ℝ} (hw : IsMaximiser (2 * L) A' w) :
    ∃ ω : ℝ, (ω = 1 ∨ ω = -1) ∧
      0 ≤ v ⬝ᵥ del I (ω • w) ∧
      lam1 * mass I w + (lam1 - lam2) *
        (del I (ω • w) ⬝ᵥ del I (ω • w) - (v ⬝ᵥ del I (ω • w)) ^ 2)
        ≤ (2 * lam1 + Delta) * mu := by
  classical
  obtain ⟨hw1, hwmax⟩ := hw
  -- mu < 1
  have hmu0 : 0 ≤ mu := le_trans (mass_nonneg ∅ v) (hmu ∅ (by simp))
  have hmu1 : mu < 1 := by nlinarith
  -- the candidate u = del I v / |del I v|
  have hIc : I.card ≤ 4 * L := by omega
  have hmI : mass I v ≤ mu := hmu I hIc
  set c2 : ℝ := del I v ⬝ᵥ del I v with hc2
  have hc2eq : c2 = 1 - mass I v := by rw [hc2, del_dot_del, hv1]
  have hc2pos : 0 < c2 := by rw [hc2eq]; linarith
  have hc2le : c2 ≤ 1 := by rw [hc2eq]; linarith [mass_nonneg I v]
  set s : ℝ := Real.sqrt c2 with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hc2pos
  have hs2 : s ^ 2 = c2 := Real.sq_sqrt hc2pos.le
  set u : ι → ℝ := s⁻¹ • del I v with hu
  have hu1 : u ⬝ᵥ u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul, ← hc2, smul_eq_mul, smul_eq_mul, ← hs2]
    field_simp
  have hPhiu : lam1 - (2 * lam1 + Delta) * mu ≤ Phi (2 * L) A' u := by
    apply le_Phi
    intro J hJ
    have hcard : (I ∪ J).card ≤ 4 * L := by
      have := Finset.card_union_le I J; omega
    have hdel : del J u = s⁻¹ • del (I ∪ J) v := by rw [hu, del_smul, del_del]
    have hvan : ∀ i ∈ I, del J u i = 0 := by
      intro i hi
      rw [hdel]
      simp [del, hi]
    rw [qf_agree hAA hvan, hdel, qf_smul]
    have hbase := step1_del hA hv1 hv hlam hD hlow (I ∪ J) (hmu _ hcard)
    have hpos : 0 < lam1 - (2 * lam1 + Delta) * mu := by linarith
    have hinv : (s⁻¹) ^ 2 = c2⁻¹ := by rw [inv_pow, hs2]
    rw [hinv]
    have hge1 : 1 ≤ c2⁻¹ := by
      rw [one_le_inv₀ hc2pos]; exact hc2le
    nlinarith
  have hPhiw : lam1 - (2 * lam1 + Delta) * mu ≤ Phi (2 * L) A' w := le_trans hPhiu (hwmax u hu1)
  -- choose the sign
  have key : ∀ ω : ℝ, (ω = 1 ∨ ω = -1) → 0 ≤ v ⬝ᵥ del I (ω • w) →
      lam1 * mass I w + (lam1 - lam2) *
        (del I (ω • w) ⬝ᵥ del I (ω • w) - (v ⬝ᵥ del I (ω • w)) ^ 2)
        ≤ (2 * lam1 + Delta) * mu := by
    intro ω hω _
    have hPhiω : Phi (2 * L) A' (ω • w) = Phi (2 * L) A' w := by
      rcases hω with h | h
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_1
      · rw [h, one_smul]
      · rw [h, neg_one_smul, Phi_neg]
    have h1 : Phi (2 * L) A' (ω • w) ≤ qf A' (del I (ω • w)) := Phi_le A' _ hI
    rw [qf_agree hAA (del_vanish I _)] at h1
    have h2 := hgap (del I (ω • w))
    have hnorm : del I (ω • w) ⬝ᵥ del I (ω • w) = 1 - mass I w := by
      rw [del_smul, smul_dotProduct, dotProduct_smul, del_dot_del, hw1]
      rcases hω with h | h <;> rw [h] <;> simp
    rw [hnorm] at h2 ⊢
    nlinarith
  by_cases hsign : 0 ≤ v ⬝ᵥ del I w
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rwa [one_smul]
    · exact key 1 (Or.inl rfl) (by rwa [one_smul])
  · have hneg : 0 ≤ v ⬝ᵥ del I ((-1 : ℝ) • w) := by
      rw [neg_one_smul, del_neg, dotProduct_neg]; linarith [not_le.1 hsign]
    exact ⟨-1, Or.inr rfl, hneg, key (-1) (Or.inr rfl) hneg⟩

/-! ### Distance to the top eigenvector, and Theorem A (core, q = 2) -/

theorem cs (x y : ι → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) x y
  have e1 : ∑ i, x i ^ 2 = ∑ i, x i * x i := Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ i, y i ^ 2 = ∑ i, y i * y i := Finset.sum_congr rfl (fun i _ => by ring)
  rw [e1, e2] at h
  exact h

/-- Lemma 0 (ii), first half: `|x - v|^2 ≤ a + 2 b`. -/
theorem dist_bound {v x : ι → ℝ} {a : ℝ} (hv1 : v ⬝ᵥ v = 1) (hx : x ⬝ᵥ x = 1 - a) (ha : 0 ≤ a)
    (hp : 0 ≤ v ⬝ᵥ x) :
    (x - v) ⬝ᵥ (x - v) ≤ a + 2 * (x ⬝ᵥ x - (v ⬝ᵥ x) ^ 2) := by
  have hcs := cs v x
  rw [hv1, hx] at hcs
  have hexp : (x - v) ⬝ᵥ (x - v) = x ⬝ᵥ x - 2 * (v ⬝ᵥ x) + 1 := by
    simp only [sub_dotProduct, dotProduct_sub]
    rw [hv1, dotProduct_comm x v]; ring
  rw [hexp, hx]
  have hp1 : v ⬝ᵥ x ≤ 1 := by nlinarith
  nlinarith

/-- Coordinates where `x` has the wrong sign against a not-small coordinate of `v` are few. -/
theorem far_count (x v : ι → ℝ) (S : Finset ι) (θ N : ℝ) (hN : 0 ≤ N)
    (hS : ∀ i ∈ S, x i * v i ≤ 0 ∧ θ ≤ v i ^ 2 * N) :
    (S.card : ℝ) * θ ≤ N * ((x - v) ⬝ᵥ (x - v)) := by
  have h1 : (S.card : ℝ) * θ = ∑ _i ∈ S, θ := by simp
  have h2 : ∑ _i ∈ S, θ ≤ ∑ i ∈ S, N * ((x - v) i * (x - v) i) := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    obtain ⟨hs, ht⟩ := hS i hi
    have : v i ^ 2 ≤ (x - v) i * (x - v) i := by
      simp only [Pi.sub_apply]; nlinarith [sq_nonneg (x i)]
    nlinarith
  have h3 : ∑ i ∈ S, N * ((x - v) i * (x - v) i) ≤ N * ((x - v) ⬝ᵥ (x - v)) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => mul_nonneg hN (mul_self_nonneg _))
  linarith

/-- The hypotheses of Theorem A on the unperturbed matrix `A` with top eigenvector `v`. -/
structure Spectral (A : Matrix ι ι ℝ) (v : ι → ℝ) (lam1 lam2 Delta mu : ℝ) (L : ℕ) : Prop where
  symm : A.IsSymm
  unit : v ⬝ᵥ v = 1
  eig : A.mulVec v = lam1 • v
  pos : 0 < lam1
  gap : lam2 < lam1
  deg : 0 ≤ Delta
  low : ∀ x : ι → ℝ, -Delta * (x ⬝ᵥ x) ≤ qf A x
  top : ∀ x : ι → ℝ, qf A x ≤ lam1 * (v ⬝ᵥ x) ^ 2 + lam2 * (x ⬝ᵥ x - (v ⬝ᵥ x) ^ 2)
  flat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu
  small : (2 * lam1 + Delta) * mu < lam1

/-- Lemma 0 with conclusion (ii): a sign `ω` and the set of wrong-sign coordinates. -/
theorem lemma0_count {A A' : Matrix ι ι ℝ} {v : ι → ℝ} {lam1 lam2 Delta mu : ℝ} {L : ℕ}
    (S : Spectral A v lam1 lam2 Delta mu L) {ρ eps0 : ℝ} (hρ1 : 1 ≤ ρ * lam1)
    (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ)
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, ¬ (i ∈ I ∧ j ∈ I) → A' i j = A i j)
    {w : ι → ℝ} (hw : IsMaximiser (2 * L) A' w) :
    ∃ ω : ℝ, (ω = 1 ∨ ω = -1) ∧
      ((univ.filter (fun i => i ∉ I ∧ eps0 ^ 2 ≤ v i ^ 2 * (Fintype.card ι : ℝ) ∧
          ω * w i * v i ≤ 0)).card : ℝ) * eps0 ^ 2
        ≤ (Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu)) := by
  obtain ⟨ω, hω, hsign, hbound⟩ :=
    lemma0 S.symm S.unit S.eig S.pos S.deg S.low S.top S.flat S.small hI hAA hw
  refine ⟨ω, hω, ?_⟩
  set x := del I (ω • w) with hx
  have ha : 0 ≤ mass I w := mass_nonneg I w
  have hnorm : x ⬝ᵥ x = 1 - mass I w := by
    rw [hx, del_smul, smul_dotProduct, dotProduct_smul, del_dot_del, hw.1]
    rcases hω with h | h <;> rw [h] <;> simp
  have hd := dist_bound S.unit hnorm ha hsign
  have hb : 0 ≤ x ⬝ᵥ x - (v ⬝ᵥ x) ^ 2 := by
    have := cs v x; rw [S.unit] at this; linarith
  have hdist : (x - v) ⬝ᵥ (x - v) ≤ ρ * ((2 * lam1 + Delta) * mu) := by
    have h1 : mass I w + 2 * (x ⬝ᵥ x - (v ⬝ᵥ x) ^ 2)
        ≤ ρ * (lam1 * mass I w + (lam1 - lam2) * (x ⬝ᵥ x - (v ⬝ᵥ x) ^ 2)) := by
      nlinarith [mul_nonneg ha (sub_nonneg.2 hρ1), mul_nonneg hb (sub_nonneg.2 hρ2)]
    have h2 := mul_le_mul_of_nonneg_left hbound hρ
    linarith
  have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hfc := far_count x v (univ.filter (fun i => i ∉ I ∧
      eps0 ^ 2 ≤ v i ^ 2 * (Fintype.card ι : ℝ) ∧ ω * w i * v i ≤ 0)) (eps0 ^ 2)
      (Fintype.card ι : ℝ) hN (by
        intro i hi
        obtain ⟨hiI, hth, hs⟩ := (Finset.mem_filter.1 hi).2
        refine ⟨?_, hth⟩
        have : x i = ω * w i := by simp [hx, del, hiI]
        rw [this]; exact hs)
  exact le_trans hfc (mul_le_mul_of_nonneg_left hdist hN)

/-- **Theorem A, core (q = 2).** Under the spectral hypotheses on `A`, if `w0` is a maximiser for
`A` and `w'` a maximiser for a matrix `A'` that differs from `A` only on `I × I`, `|I| ≤ 2L`, then
after one global sign the sign patterns of `w'` and `w0` agree outside at most
`|Small| + 2L + 2 ρ E0 n / eps0^2` coordinates; under condition (A) that is at most `n/20`. -/
theorem theoremA_core {A A' : Matrix ι ι ℝ} {v : ι → ℝ} {lam1 lam2 Delta mu : ℝ} {L : ℕ}
    (S : Spectral A v lam1 lam2 Delta mu L) {ρ eps0 : ℝ} (hρ1 : 1 ≤ ρ * lam1)
    (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ) (heps : 0 < eps0)
    {I : Finset ι} (hI : I.card ≤ 2 * L)
    (hAA : ∀ i j, ¬ (i ∈ I ∧ j ∈ I) → A' i j = A i j)
    {w0 w' : ι → ℝ} (hw0 : IsMaximiser (2 * L) A w0) (hw' : IsMaximiser (2 * L) A' w')
    (hcond : ((univ.filter (fun i => v i ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + 2 * L + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu)) / eps0 ^ 2)
        ≤ (Fintype.card ι : ℝ) / 20) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ((univ.filter (fun i => ¬ (0 < σ * w' i * w0 i))).card : ℝ) ≤ (Fintype.card ι : ℝ) / 20 := by
  classical
  obtain ⟨ω', hω', hc'⟩ := lemma0_count S hρ1 hρ2 hρ (eps0 := eps0) hI hAA hw'
  obtain ⟨ω0, hω0, hc0⟩ := lemma0_count S hρ1 hρ2 hρ (eps0 := eps0) (I := ∅) (by simp)
    (fun i j _ => rfl) hw0
  have he2 : 0 < eps0 ^ 2 := by positivity
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set E : ℝ := N * (ρ * ((2 * lam1 + Delta) * mu)) with hE
  set Sm := univ.filter (fun i => v i ^ 2 * N < eps0 ^ 2) with hSm
  set D' := univ.filter (fun i => i ∉ I ∧ eps0 ^ 2 ≤ v i ^ 2 * N ∧ ω' * w' i * v i ≤ 0) with hD'
  set D0 := univ.filter (fun i => i ∉ (∅ : Finset ι) ∧ eps0 ^ 2 ≤ v i ^ 2 * N ∧
    ω0 * w0 i * v i ≤ 0) with hD0
  have hD'c : (D'.card : ℝ) ≤ E / eps0 ^ 2 := by rw [le_div_iff₀ he2]; exact hc'
  have hD0c : (D0.card : ℝ) ≤ E / eps0 ^ 2 := by rw [le_div_iff₀ he2]; exact hc0
  refine ⟨ω' * ω0, ?_, ?_⟩
  · rcases hω' with h | h <;> rcases hω0 with h0 | h0 <;> rw [h, h0] <;> norm_num
  · have hsub : univ.filter (fun i => ¬ (0 < ω' * ω0 * w' i * w0 i)) ⊆ Sm ∪ I ∪ D' ∪ D0 := by
      intro i hi
      have hbad := (Finset.mem_filter.1 hi).2
      by_contra hnot
      simp only [Finset.mem_union, not_or] at hnot
      obtain ⟨⟨⟨hSmi, hIi⟩, hD'i⟩, hD0i⟩ := hnot
      have hbig : eps0 ^ 2 ≤ v i ^ 2 * N := by
        by_contra h
        exact hSmi (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h⟩)
      have h1 : 0 < ω' * w' i * v i := by
        by_contra h
        exact hD'i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hIi, hbig, not_lt.1 h⟩)
      have h2 : 0 < ω0 * w0 i * v i := by
        by_contra h
        exact hD0i (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, hbig, not_lt.1 h⟩)
      apply hbad
      by_contra hle
      have hle' := not_lt.1 hle
      have hprod : 0 < (ω' * w' i * v i) * (ω0 * w0 i * v i) := mul_pos h1 h2
      have : (ω' * w' i * v i) * (ω0 * w0 i * v i) = (ω' * ω0 * w' i * w0 i) * v i ^ 2 := by ring
      rw [this] at hprod
      nlinarith [sq_nonneg (v i)]
    have hcard : ((univ.filter (fun i => ¬ (0 < ω' * ω0 * w' i * w0 i))).card : ℝ)
        ≤ (Sm.card : ℝ) + (I.card : ℝ) + (D'.card : ℝ) + (D0.card : ℝ) := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (Sm ∪ I ∪ D') D0
      have h3 := Finset.card_union_le (Sm ∪ I) D'
      have h4 := Finset.card_union_le Sm I
      have : (univ.filter (fun i => ¬ (0 < ω' * ω0 * w' i * w0 i))).card
          ≤ Sm.card + I.card + D'.card + D0.card := by omega
      exact_mod_cast this
    have hIr : (I.card : ℝ) ≤ 2 * L := by exact_mod_cast hI
    have : 2 * (E / eps0 ^ 2) = E / eps0 ^ 2 + E / eps0 ^ 2 := by ring
    linarith

/-- Condition (A) implies `E0 < lam1`, as in the first lines of the proof of Theorem A:
`eps0^2 ≤ 20/19` because at most `n/20` coordinates are small, and `ρ E0 ≤ eps0^2 / 40`. -/
theorem small_of_cond [Nonempty ι] {v : ι → ℝ} {lam1 Delta mu ρ eps0 : ℝ} {L : ℕ}
    (hv1 : v ⬝ᵥ v = 1) (hlam : 0 < lam1) (hD : 0 ≤ Delta) (hmu : 0 ≤ mu)
    (hρ1 : 1 ≤ ρ * lam1) (hρ : 0 ≤ ρ) (heps : 0 < eps0)
    (hcond : ((univ.filter (fun i => v i ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + 2 * L + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu)) / eps0 ^ 2)
        ≤ (Fintype.card ι : ℝ) / 20) :
    (2 * lam1 + Delta) * mu < lam1 := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have he2 : 0 < eps0 ^ 2 := by positivity
  set E0 : ℝ := (2 * lam1 + Delta) * mu with hE0
  have hE0nn : 0 ≤ E0 := mul_nonneg (by linarith) hmu
  set Sm := univ.filter (fun i => v i ^ 2 * N < eps0 ^ 2) with hSm
  have hterm : 0 ≤ N * (ρ * E0) / eps0 ^ 2 :=
    div_nonneg (mul_nonneg hNpos.le (mul_nonneg hρ hE0nn)) he2.le
  have hL : (0 : ℝ) ≤ 2 * (L : ℝ) := by positivity
  have hSmc : (Sm.card : ℝ) ≤ N / 20 := by linarith
  -- eps0^2 * (number of non-small coordinates) ≤ N
  have hbig : eps0 ^ 2 * ((Smᶜ).card : ℝ) ≤ N := by
    have h1 : eps0 ^ 2 * ((Smᶜ).card : ℝ) = ∑ _i ∈ Smᶜ, eps0 ^ 2 := by simp [mul_comm]
    have h2 : ∑ _i ∈ Smᶜ, eps0 ^ 2 ≤ ∑ i ∈ Smᶜ, v i ^ 2 * N := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have : i ∉ Sm := Finset.mem_compl.1 hi
      by_contra hlt
      exact this (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hlt⟩)
    have h3 : ∑ i ∈ Smᶜ, v i ^ 2 * N ≤ ∑ i, v i ^ 2 * N :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (sq_nonneg _) hNpos.le)
    have h4 : ∑ i, v i ^ 2 * N = N := by
      rw [← Finset.sum_mul]
      have : ∑ i, v i ^ 2 = v ⬝ᵥ v := by
        unfold dotProduct; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hv1, one_mul]
    linarith
  have hcompl : ((Smᶜ).card : ℝ) = N - Sm.card := by
    have := Finset.card_compl Sm
    rw [this, hN, Nat.cast_sub (Finset.card_le_univ Sm)]
  have heps2 : eps0 ^ 2 ≤ 20 / 19 := by
    rw [hcompl] at hbig
    have : eps0 ^ 2 * (N * (19 / 20)) ≤ N := by nlinarith
    have h19 : eps0 ^ 2 * (19 / 20) ≤ 1 := by
      by_contra hgt
      have := not_le.1 hgt
      nlinarith
    linarith
  have hρE : ρ * E0 ≤ eps0 ^ 2 / 40 := by
    have h1 : 2 * (N * (ρ * E0) / eps0 ^ 2) ≤ N / 20 := by
      have hSm0 : (0 : ℝ) ≤ (Sm.card : ℝ) := Nat.cast_nonneg _
      linarith
    have h2 : N * (ρ * E0) / eps0 ^ 2 ≤ N / 40 := by linarith
    rw [div_le_iff₀ he2] at h2
    have h3 : N * (ρ * E0) ≤ N * (eps0 ^ 2 / 40) := by linarith
    exact le_of_mul_le_mul_left h3 hNpos
  have h5 : E0 ≤ lam1 * (ρ * E0) := by nlinarith
  have h6 : lam1 * (ρ * E0) ≤ lam1 * (1 / 38) := by
    apply mul_le_mul_of_nonneg_left _ hlam.le
    linarith
  linarith

/-! ### Theorem A on a graph: signed adjacency matrices, labelings, goodness -/

section Graph

variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- The sign `(-1)^b`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- A labeling gives each edge a bit; values off the edges are ignored. -/
abbrev Labeling (ι : Type) := Sym2 ι → Bool

/-- The signed adjacency matrix `A(c)`: `(-1)^(c_e)` on the edge `e`, zero elsewhere. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_2
def signedAdj (c : Labeling ι) : Matrix ι ι ℝ :=
  fun i j => if G.Adj i j then sgn (c s(i, j)) else 0

/-- `c + a` over `Z/2`. -/
def addLab (c a : Labeling ι) : Labeling ι := fun e => xor (c e) (a e)

/-- The edges on which `a` is nonzero. -/
def supp (a : Labeling ι) : Finset (Sym2 ι) := G.edgeFinset.filter (fun e => a e = true)

/-- The endpoints of the support of `a`. -/
noncomputable def ends (a : Labeling ι) : Finset ι := by
  classical exact univ.filter (fun i => ∃ j, G.Adj i j ∧ a s(i, j) = true)

/-- The two endpoints of an unordered pair. -/
def pairSet : Sym2 ι → Finset ι :=
  Sym2.lift ⟨fun i j => {i, j}, fun i j => Finset.pair_comm i j⟩

private theorem wm__gh_jkivilin_ebd82a5a_2 : True := trivial

theorem pairSet_card (e : Sym2 ι) : (pairSet e).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ i j => exact Finset.card_le_two

/-- (F4): at most two endpoints per edge of the support. -/
theorem ends_card (a : Labeling ι) : (ends G a).card ≤ 2 * (supp G a).card := by
  classical
  have hsub : ends G a ⊆ (supp G a).biUnion pairSet := by
    intro i hi
    unfold ends at hi
    obtain ⟨j, hadj, ha⟩ := (Finset.mem_filter.1 hi).2
    refine Finset.mem_biUnion.2 ⟨s(i, j), ?_, ?_⟩
    · unfold supp
      exact Finset.mem_filter.2 ⟨by simpa [SimpleGraph.mem_edgeFinset] using hadj, ha⟩
    · simp [pairSet]
  calc (ends G a).card ≤ ((supp G a).biUnion pairSet).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ supp G a, (pairSet e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ supp G a, 2 := Finset.sum_le_sum (fun e _ => pairSet_card e)
    _ = 2 * (supp G a).card := by simp [mul_comm]

/-- (F4): `A(c + a)` and `A(c)` differ only in entries with both indices among the endpoints. -/
theorem signedAdj_agree (c a : Labeling ι) (i j : ι) (h : ¬ (i ∈ ends G a ∧ j ∈ ends G a)) :
    signedAdj G (addLab c a) i j = signedAdj G c i j := by
  classical
  unfold signedAdj
  by_cases hadj : G.Adj i j
  · simp only [hadj, ite_true]
    by_cases ha : a s(i, j) = true
    · exfalso
      apply h
      unfold ends
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hadj, ha⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hadj.symm, ?_⟩⟩
      rw [Sym2.eq_swap]; exact ha
    · have : a s(i, j) = false := by simpa using ha
      simp [addLab, this]
  · simp [hadj]

theorem signedAdj_symm (c : Labeling ι) : (signedAdj G c).IsSymm := by
  ext i j
  show signedAdj G c j i = signedAdj G c i j
  unfold signedAdj
  by_cases h : G.Adj i j
  · simp only [h, h.symm, ite_true]; rw [Sym2.eq_swap]
  · have h' : ¬ G.Adj j i := fun hh => h hh.symm
    simp only [h, h', ite_false]

/-- A decoder that reads its labels off a deletion-robust maximiser of `A(c)`:
label `true` on the negative coordinates, `false` on the positive ones, anything on the zero
coordinates. Which maximiser, and its sign, are free. -/
def IsSpectralDecoder (L : ℕ) (s : Labeling ι → ι → Bool) : Prop :=
  ∀ c, ∃ w : ι → ℝ, IsMaximiser (2 * L) (signedAdj G c) w ∧
    ∀ i, w i ≠ 0 → s c i = decide (w i < 0)

/-- `c` is `L`-good for `s` (Xiao (4.2), q = 2): for every `a` supported on at most `L` edges,
`s(c + a) - s(c)` agrees with a constant outside at most `n/20` vertices. -/
def LGood (L : ℕ) (s : Labeling ι → ι → Bool) (c : Labeling ι) : Prop :=
  ∀ a : Labeling ι, (supp G a).card ≤ L → ∃ k : Bool,
    ((univ.filter (fun i => xor (s (addLab c a) i) (s c i) ≠ k)).card : ℝ)
      ≤ (Fintype.card ι : ℝ) / 20

/-- **Theorem A (q = 2), endpoint form.** If the signed adjacency matrix of `c` satisfies the
spectral hypotheses and condition (A), then for every spectral decoder `s` and every perturbation
`a` whose support has at most `2L` endpoints, `s(c + a) - s(c)` is constant outside `n/20`
vertices. -/
theorem theoremA_ends {L : ℕ} {s : Labeling ι → ι → Bool} (hs : IsSpectralDecoder G L s)
    {c : Labeling ι} {v : ι → ℝ} {lam1 lam2 Delta mu : ℝ}
    (S : Spectral (signedAdj G c) v lam1 lam2 Delta mu L) {ρ eps0 : ℝ} (hρ1 : 1 ≤ ρ * lam1)
    (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ) (heps : 0 < eps0)
    (hcond : ((univ.filter (fun i => v i ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + 2 * L + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu)) / eps0 ^ 2)
        ≤ (Fintype.card ι : ℝ) / 20) :
    ∀ a : Labeling ι, (ends G a).card ≤ 2 * L → ∃ k : Bool,
      ((univ.filter (fun i => xor (s (addLab c a) i) (s c i) ≠ k)).card : ℝ)
        ≤ (Fintype.card ι : ℝ) / 20 := by
  classical
  intro a hI
  obtain ⟨w0, hw0, hl0⟩ := hs c
  obtain ⟨w', hw', hl'⟩ := hs (addLab c a)
  obtain ⟨σ, hσ, hcount⟩ := theoremA_core S hρ1 hρ2 hρ heps hI
    (fun i j h => signedAdj_agree G c a i j h) hw0 hw' hcond
  refine ⟨decide (σ = -1), le_trans ?_ hcount⟩
  have hsub : univ.filter (fun i => xor (s (addLab c a) i) (s c i) ≠ decide (σ = -1))
      ⊆ univ.filter (fun i => ¬ (0 < σ * w' i * w0 i)) := by
    intro i hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hpos => ?_⟩
    apply (Finset.mem_filter.1 hi).2
    have hne' : w' i ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
    have hne0 : w0 i ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
    rw [hl' i hne', hl0 i hne0]
    rcases hσ with h | h
    · rw [h] at hpos ⊢
      have hp : 0 < w' i * w0 i := by simpa using hpos
      have hiff : (w' i < 0) ↔ (w0 i < 0) := by
        constructor
        · intro h1; by_contra h2; nlinarith [not_lt.1 h2]
        · intro h1; by_contra h2; nlinarith [not_lt.1 h2]
      have hne : (1 : ℝ) ≠ -1 := by norm_num
      by_cases h0 : w0 i < 0
      · simp [hiff.2 h0, h0, hne]
      · have h1 : ¬ w' i < 0 := fun h1 => h0 (hiff.1 h1)
        simp [h1, h0, hne]
    · rw [h] at hpos ⊢
      have hp : w' i * w0 i < 0 := by linarith
      by_cases h0 : w0 i < 0
      · have h1 : ¬ w' i < 0 := fun h1 => by nlinarith
        simp [h1, h0]
      · have h1 : w' i < 0 := by
          by_contra h1; nlinarith [not_lt.1 h1, not_lt.1 h0]
        simp [h1, h0]
  exact_mod_cast Finset.card_le_card hsub

/-- **Theorem A (q = 2).** If the signed adjacency matrix of `c` satisfies the spectral
hypotheses and condition (A), then `c` is `L`-good for every spectral decoder. -/
theorem theoremA {L : ℕ} {s : Labeling ι → ι → Bool} (hs : IsSpectralDecoder G L s)
    {c : Labeling ι} {v : ι → ℝ} {lam1 lam2 Delta mu : ℝ}
    (S : Spectral (signedAdj G c) v lam1 lam2 Delta mu L) {ρ eps0 : ℝ} (hρ1 : 1 ≤ ρ * lam1)
    (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ) (heps : 0 < eps0)
    (hcond : ((univ.filter (fun i => v i ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + 2 * L + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu)) / eps0 ^ 2)
        ≤ (Fintype.card ι : ℝ) / 20) :
    LGood G L s c := fun a ha =>
  theoremA_ends G hs S hρ1 hρ2 hρ heps hcond a (le_trans (ends_card G a) (by omega))


/-! ### (F1): the lower bound of the form from the degree -/

theorem sgn_abs (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

/-- (F1): if every vertex has at most `Delta` neighbours, `x^T A(c) x ≥ -Delta |x|^2`. -/
theorem signedAdj_low (c : Labeling ι) (Delta : ℝ)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta) (x : ι → ℝ) :
    -Delta * (x ⬝ᵥ x) ≤ qf (signedAdj G c) x := by
  have hterm : ∀ i j, -((if G.Adj i j then (1 : ℝ) else 0) * (x i ^ 2 + x j ^ 2) / 2)
      ≤ x i * (signedAdj G c i j * x j) := by
    intro i j
    unfold signedAdj
    by_cases h : G.Adj i j
    · simp only [h, ite_true]
      rcases sgn_abs (c s(i, j)) with hs | hs <;> rw [hs] <;>
        nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
    · simp [h]
  have hqf : qf (signedAdj G c) x = ∑ i, ∑ j, x i * (signedAdj G c i j * x j) := by
    unfold qf dotProduct mulVec dotProduct
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  have h1 : ∑ i, ∑ j, -((if G.Adj i j then (1 : ℝ) else 0) * (x i ^ 2 + x j ^ 2) / 2)
      ≤ qf (signedAdj G c) x := by
    rw [hqf]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
  have h2 : ∑ i, ∑ j, ((if G.Adj i j then (1 : ℝ) else 0) * (x i ^ 2 + x j ^ 2) / 2)
      = ∑ i, (∑ j, (if G.Adj i j then (1 : ℝ) else 0)) * x i ^ 2 := by
    have e1 : ∑ i, ∑ j, ((if G.Adj i j then (1 : ℝ) else 0) * (x i ^ 2 + x j ^ 2) / 2)
        = (∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * x i ^ 2) / 2
          + (∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * x j ^ 2) / 2 := by
      rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have e2 : ∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * x j ^ 2
        = ∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * x i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      by_cases h : G.Adj i j
      · simp [h, h.symm]
      · have h' : ¬ G.Adj j i := fun hh => h hh.symm
        simp [h, h']
    rw [e1, e2]
    have e3 : ∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * x i ^ 2
        = ∑ i, (∑ j, (if G.Adj i j then (1 : ℝ) else 0)) * x i ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
    rw [e3]; ring
  have h3 : ∑ i, (∑ j, (if G.Adj i j then (1 : ℝ) else 0)) * x i ^ 2 ≤ Delta * (x ⬝ᵥ x) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := hdeg i
    nlinarith [sq_nonneg (x i)]
  have h4 : ∑ i, ∑ j, -((if G.Adj i j then (1 : ℝ) else 0) * (x i ^ 2 + x j ^ 2) / 2)
      = -∑ i, ∑ j, ((if G.Adj i j then (1 : ℝ) else 0) * (x i ^ 2 + x j ^ 2) / 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_neg_distrib])
  rw [h4, h2] at h1
  linarith

/-! ### Maximisers exist -/

theorem del_continuous (J : Finset ι) : Continuous (del J) := by
  refine continuous_pi (fun i => ?_)
  by_cases h : i ∈ J
  · simp only [del, h, ite_true]; exact continuous_const
  · simp only [del, h, ite_false]; exact continuous_apply i

theorem qf_continuous (A : Matrix ι ι ℝ) : Continuous (qf A) := by
  unfold qf dotProduct mulVec dotProduct
  fun_prop

theorem Phi_continuous (M : ℕ) (A : Matrix ι ι ℝ) : Continuous (Phi M A) := by
  unfold Phi
  exact Continuous.finset_inf'_apply (small_nonempty M)
    (fun J _ => (qf_continuous A).comp (del_continuous J))

theorem exists_maximiser [Nonempty ι] (M : ℕ) (A : Matrix ι ι ℝ) : ∃ w, IsMaximiser M A w := by
  classical
  let S : Set (ι → ℝ) := {w | w ⬝ᵥ w = 1}
  have hclosed : IsClosed S := by
    have hc : Continuous (fun w : ι → ℝ => w ⬝ᵥ w) := by unfold dotProduct; fun_prop
    exact isClosed_eq hc continuous_const
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset ?_
    intro w hw
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hw1 : w ⬝ᵥ w = 1 := hw
    have hle : w i * w i ≤ w ⬝ᵥ w := by
      unfold dotProduct
      exact Finset.single_le_sum (f := fun i => w i * w i) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hcompact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hne : S.Nonempty := by
    refine ⟨Pi.single i0 1, ?_⟩
    show Pi.single i0 (1 : ℝ) ⬝ᵥ Pi.single i0 1 = 1
    simp
  obtain ⟨w, hwS, hmax⟩ := hcompact.exists_isMaxOn hne (Phi_continuous M A).continuousOn
  exact ⟨w, hwS, fun u hu => hmax hu⟩

/-! ### Gauge transformations (F2), (F3) and an equivariant spectral decoder -/

/-- The coboundary `B^T g` over `Z/2`: the edge `{i, j}` gets `g i + g j`. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_3
def gauge (g : ι → Bool) : Labeling ι :=
  Sym2.lift ⟨fun i j => xor (g i) (g j), fun i j => Bool.xor_comm _ _⟩

@[simp] theorem gauge_mk (g : ι → Bool) (i j : ι) : gauge g s(i, j) = xor (g i) (g j) := rfl

/-- `D_g w`: flip the sign of the coordinates with `g i = true`. -/
def flip (g : ι → Bool) (w : ι → ℝ) : ι → ℝ := fun i => sgn (g i) * w i

private theorem wm__gh_jkivilin_ebd82a5a_3 : True := trivial

theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

theorem sgn_mul_self (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]

/-- Two labelings that agree on the edges of `G`. -/
def EdgeEq (c c' : Labeling ι) : Prop := ∀ i j, G.Adj i j → c s(i, j) = c' s(i, j)

theorem signedAdj_congr {c c' : Labeling ι} (h : EdgeEq G c c') : signedAdj G c = signedAdj G c' := by
  funext i j
  unfold signedAdj
  by_cases hadj : G.Adj i j
  · simp only [hadj, ite_true]; rw [h i j hadj]
  · simp only [hadj, ite_false]

/-- (F2): `A(c + B^T g) = D_g A(c) D_g`. -/
theorem signedAdj_gauge (c : Labeling ι) (g : ι → Bool) (i j : ι) :
    signedAdj G (addLab c (gauge g)) i j = sgn (g i) * signedAdj G c i j * sgn (g j) := by
  unfold signedAdj
  by_cases hadj : G.Adj i j
  · simp only [hadj, ite_true, addLab, gauge_mk, sgn_xor]; ring
  · simp only [hadj, ite_false]; ring

theorem qf_gauge (c : Labeling ι) (g : ι → Bool) (x : ι → ℝ) :
    qf (signedAdj G (addLab c (gauge g))) (flip g x) = qf (signedAdj G c) x := by
  unfold qf dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show flip g x i * (signedAdj G (addLab c (gauge g)) i j * flip g x j)
    = x i * (signedAdj G c i j * x j)
  rw [signedAdj_gauge]
  unfold flip
  have h1 := sgn_mul_self (g i)
  have h2 := sgn_mul_self (g j)
  calc sgn (g i) * x i * (sgn (g i) * signedAdj G c i j * sgn (g j) * (sgn (g j) * x j))
      = (sgn (g i) * sgn (g i)) * (sgn (g j) * sgn (g j)) * (x i * (signedAdj G c i j * x j)) := by
        ring
    _ = x i * (signedAdj G c i j * x j) := by rw [h1, h2]; ring

theorem del_flip (J : Finset ι) (g : ι → Bool) (w : ι → ℝ) : del J (flip g w) = flip g (del J w) := by
  funext i
  by_cases h : i ∈ J <;> simp [del, flip, h]

theorem flip_dot (g : ι → Bool) (w : ι → ℝ) : flip g w ⬝ᵥ flip g w = w ⬝ᵥ w := by
  unfold dotProduct flip
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := sgn_mul_self (g i)
  calc sgn (g i) * w i * (sgn (g i) * w i) = (sgn (g i) * sgn (g i)) * (w i * w i) := by ring
    _ = w i * w i := by rw [h]; ring

theorem flip_flip (g : ι → Bool) (w : ι → ℝ) : flip g (flip g w) = w := by
  funext i
  unfold flip
  have h := sgn_mul_self (g i)
  calc sgn (g i) * (sgn (g i) * w i) = (sgn (g i) * sgn (g i)) * w i := by ring
    _ = w i := by rw [h]; ring

theorem Phi_gauge (M : ℕ) (c : Labeling ι) (g : ι → Bool) (w : ι → ℝ) :
    Phi M (signedAdj G (addLab c (gauge g))) (flip g w) = Phi M (signedAdj G c) w := by
  unfold Phi
  congr 1
  funext J
  rw [del_flip, qf_gauge]

/-- Maximisers transform by `D_g` under a gauge transformation. -/
theorem isMaximiser_gauge {M : ℕ} {c : Labeling ι} (g : ι → Bool) {w : ι → ℝ}
    (hw : IsMaximiser M (signedAdj G c) w) :
    IsMaximiser M (signedAdj G (addLab c (gauge g))) (flip g w) := by
  refine ⟨by rw [flip_dot]; exact hw.1, fun u hu => ?_⟩
  rw [Phi_gauge]
  have h1 : Phi M (signedAdj G (addLab c (gauge g))) u
      = Phi M (signedAdj G c) (flip g u) := by
    conv_lhs => rw [← flip_flip g u]
    rw [Phi_gauge]
  rw [h1]
  exact hw.2 _ (by rw [flip_dot]; exact hu)

/-- (F3): on a connected graph a function that is constant along edges is constant. -/
theorem const_of_edges (hG : G.Connected) (d : ι → Bool) (hd : ∀ i j, G.Adj i j → d i = d j) :
    ∀ i j, d i = d j := by
  intro i j
  obtain ⟨p⟩ := hG.preconnected i j
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hd _ _ h).trans ih

/-- Gauge equivalence of labelings, on the edges of `G`. -/
def gaugeSetoid : Setoid (Labeling ι) where
  r c c' := ∃ g : ι → Bool, EdgeEq G c' (addLab c (gauge g))
  iseqv := {
    refl := fun c => ⟨fun _ => false, fun i j _ => by simp [addLab]⟩
    symm := by
      rintro c c' ⟨g, hg⟩
      refine ⟨g, fun i j hadj => ?_⟩
      have := hg i j hadj
      simp only [addLab, gauge_mk] at this ⊢
      rw [this]
      cases c s(i, j) <;> cases g i <;> cases g j <;> rfl
    trans := by
      rintro c c' c'' ⟨g, hg⟩ ⟨g', hg'⟩
      refine ⟨fun i => xor (g i) (g' i), fun i j hadj => ?_⟩
      have h1 := hg i j hadj
      have h2 := hg' i j hadj
      simp only [addLab, gauge_mk] at h1 h2 ⊢
      rw [h2, h1]
      cases c s(i, j) <;> cases g i <;> cases g j <;> cases g' i <;> cases g' j <;> rfl }

/-- The chosen representative of the gauge class of `c`. -/
noncomputable def rep (q : Quotient (gaugeSetoid G)) : Labeling ι := q.out

/-- The chosen maximiser on the representative of a class. -/
noncomputable def wmax [Nonempty ι] (L : ℕ) (q : Quotient (gaugeSetoid G)) : ι → ℝ :=
  Classical.choose (exists_maximiser (2 * L) (signedAdj G (rep G q)))

theorem wmax_spec [Nonempty ι] (L : ℕ) (q : Quotient (gaugeSetoid G)) :
    IsMaximiser (2 * L) (signedAdj G (rep G q)) (wmax G L q) :=
  Classical.choose_spec (exists_maximiser (2 * L) (signedAdj G (rep G q)))

theorem rep_rel (c : Labeling ι) :
    ∃ g : ι → Bool, EdgeEq G c (addLab (rep G (Quotient.mk (gaugeSetoid G) c)) (gauge g)) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (gaugeSetoid G) c))

/-- A gauge taking the representative of the class of `c` to `c`. -/
noncomputable def gaugeOf (c : Labeling ι) : ι → Bool := Classical.choose (rep_rel G c)

theorem gaugeOf_spec (c : Labeling ι) :
    EdgeEq G c (addLab (rep G (Quotient.mk (gaugeSetoid G) c)) (gauge (gaugeOf G c))) :=
  Classical.choose_spec (rep_rel G c)

/-- The decoder of project 351, Section 10 (q = 2): labels of the chosen maximiser on the
representative, shifted by the gauge. -/
noncomputable def eqDecoder [Nonempty ι] (L : ℕ) (c : Labeling ι) : ι → Bool :=
  fun i => xor (decide (wmax G L (Quotient.mk (gaugeSetoid G) c) i < 0)) (gaugeOf G c i)

/-- The decoder is a spectral decoder. -/
theorem eqDecoder_spectral [Nonempty ι] (L : ℕ) : IsSpectralDecoder G L (eqDecoder G L) := by
  intro c
  set q := Quotient.mk (gaugeSetoid G) c with hq
  refine ⟨flip (gaugeOf G c) (wmax G L q), ?_, ?_⟩
  · rw [signedAdj_congr G (gaugeOf_spec G c)]
    exact isMaximiser_gauge G _ (wmax_spec G L q)
  · intro i hi
    unfold eqDecoder flip at *
    rw [← hq]
    cases hg : gaugeOf G c i
    · simp [sgn]
    · rw [hg] at hi
      have hne : wmax G L q i ≠ 0 := fun h0 => hi (by simp [h0])
      by_cases hneg : wmax G L q i < 0
      · have : ¬ (sgn true * wmax G L q i < 0) := by simp [sgn]; linarith
        simp [hneg, this]
      · have hpos : 0 < wmax G L q i := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hne)
        have : sgn true * wmax G L q i < 0 := by simp [sgn]; linarith
        simp [hneg, this]

/-- **Equivariance (Xiao (4.1), q = 2)** on a connected graph:
`s(c + B^T h) = s(c) + h` up to a constant. -/
theorem eqDecoder_equivariant [Nonempty ι] (hG : G.Connected) (L : ℕ) (c : Labeling ι)
    (h : ι → Bool) :
    ∃ k : Bool, ∀ i, eqDecoder G L (addLab c (gauge h)) i = xor (xor (eqDecoder G L c i) (h i)) k := by
  have hq : Quotient.mk (gaugeSetoid G) (addLab c (gauge h)) = Quotient.mk (gaugeSetoid G) c :=
    Quotient.sound (show (gaugeSetoid G).r _ _ from
      (gaugeSetoid G).iseqv.symm ⟨h, fun i j _ => rfl⟩)
  have h1 := gaugeOf_spec G (addLab c (gauge h))
  rw [hq] at h1
  have h0 := gaugeOf_spec G c
  set c0 := rep G (Quotient.mk (gaugeSetoid G) c) with hc0
  set g' := gaugeOf G (addLab c (gauge h)) with hg'
  set g := gaugeOf G c with hg
  have hd : ∀ i j, G.Adj i j →
      xor (xor (g' i) (g i)) (h i) = xor (xor (g' j) (g j)) (h j) := by
    intro i j hadj
    have e1 := h1 i j hadj
    have e0 := h0 i j hadj
    simp only [addLab, gauge_mk] at e1 e0
    rw [e0] at e1
    revert e1
    cases c0 s(i, j) <;> cases g i <;> cases g j <;> cases g' i <;> cases g' j <;>
      cases h i <;> cases h j <;> simp
  obtain ⟨i0⟩ := ‹Nonempty ι›
  refine ⟨xor (xor (g' i0) (g i0)) (h i0), fun i => ?_⟩
  have hconst := const_of_edges G hG (fun i => xor (xor (g' i) (g i)) (h i)) hd i i0
  unfold eqDecoder
  rw [hq, ← hg', ← hg, ← hconst]
  cases decide (wmax G L (Quotient.mk (gaugeSetoid G) c) i < 0) <;> cases g' i <;> cases g i <;>
    cases h i <;> rfl

/-- **Theorem A for the equivariant decoder.** -/
theorem theoremA_eqDecoder [Nonempty ι] {L : ℕ} {c : Labeling ι} {v : ι → ℝ}
    {lam1 lam2 Delta mu : ℝ} (S : Spectral (signedAdj G c) v lam1 lam2 Delta mu L) {ρ eps0 : ℝ}
    (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ) (heps : 0 < eps0)
    (hcond : ((univ.filter (fun i => v i ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + 2 * L + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu)) / eps0 ^ 2)
        ≤ (Fintype.card ι : ℝ) / 20) :
    LGood G L (eqDecoder G L) c :=
  theoremA G (eqDecoder_spectral G L) S hρ1 hρ2 hρ heps hcond

/-! ### Proposition 1 of project 351: no linear decoder (matrix form, q = 2) -/

/-- The edges at the vertex `w`. -/
def inc (w : ι) : Finset (Sym2 ι) := G.edgeFinset.filter (fun e => w ∈ e)

theorem zmod2_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  revert h; revert x; decide

theorem edge_two (e : Sym2 ι) (he : e ∈ G.edgeFinset) :
    (univ.filter (fun w => w ∈ e)).card = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hne : a ≠ b := hadj.ne
    have : univ.filter (fun w => w ∈ s(a, b)) = {a, b} := by
      ext w; simp [Sym2.mem_iff]
    rw [this, Finset.card_pair hne]

/-- **Proposition 1 (matrix form).** Let `g e` be a representative of `s(1_e)` for every edge
`e`, of support at most `σ`, and suppose the equivariance equations at the vertex indicators hold:
`∑_{e ∋ w} g e = 1_w + k_w · 1` for every vertex `w`. If every vertex has at most `Delta` edges,
then `Delta * σ ≥ n - 1`. (For an additive equivariant `s`, equivariance at `1_w` is exactly this
equation; that one step is by hand in 351 NOTES Section 1.) -/
theorem prop1 [Nonempty ι] (g : Sym2 ι → ι → ZMod 2) (k : ι → ZMod 2) (σ Delta : ℕ)
    (hsupp : ∀ e ∈ G.edgeFinset, (univ.filter (fun i => g e i ≠ 0)).card ≤ σ)
    (hdeg : ∀ w, (inc G w).card ≤ Delta)
    (heq : ∀ w i, ∑ e ∈ inc G w, g e i = (if i = w then 1 else 0) + k w) :
    Fintype.card ι - 1 ≤ Delta * σ := by
  classical
  by_contra hlt
  have hlt' : Delta * σ < Fintype.card ι - 1 := not_le.1 hlt
  -- Step A: every k w is zero
  have hk : ∀ w, k w = 0 := by
    intro w
    by_contra hne
    have hk1 := zmod2_eq_one hne
    have hsub : (univ.erase w : Finset ι) ⊆ (inc G w).biUnion (fun e => univ.filter (fun i => g e i ≠ 0)) := by
      intro i hi
      have hiw : i ≠ w := (Finset.mem_erase.1 hi).1
      have hsum := heq w i
      simp only [hk1, hiw, ↓reduceIte, zero_add] at hsum
      by_contra hnot
      have hall : ∀ e ∈ inc G w, g e i = 0 := by
        intro e he
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_4
        by_contra h0
        exact hnot (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩)
      rw [Finset.sum_eq_zero hall] at hsum
      exact zero_ne_one hsum
    have h1 : (univ.erase w : Finset ι).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    have h2 : ((inc G w).biUnion (fun e => univ.filter (fun i => g e i ≠ 0))).card ≤ Delta * σ := by
      calc ((inc G w).biUnion (fun e => univ.filter (fun i => g e i ≠ 0))).card
          ≤ ∑ e ∈ inc G w, (univ.filter (fun i => g e i ≠ 0)).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ inc G w, σ :=
            Finset.sum_le_sum (fun e he => hsupp e (Finset.mem_filter.1 he).1)
        _ = (inc G w).card * σ := by simp
        _ ≤ Delta * σ := Nat.mul_le_mul_right σ (hdeg w)
    have := Finset.card_le_card hsub
    omega
  -- Step B: sum the equations over all vertices
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hsumw : ∑ w, ∑ e ∈ inc G w, g e i = 1 := by
    have : ∀ w, ∑ e ∈ inc G w, g e i = if i = w then 1 else 0 := by
      intro w; rw [heq w i, hk w, add_zero]
    rw [Finset.sum_congr rfl (fun w _ => this w)]
    simp
  have hdouble : ∑ w, ∑ e ∈ inc G w, g e i = ∑ e ∈ G.edgeFinset, (2 : ℕ) • g e i := by
    have e1 : ∀ w, ∑ e ∈ inc G w, g e i = ∑ e ∈ G.edgeFinset, if w ∈ e then g e i else 0 := by
      intro w; unfold inc; rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e he => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, edge_two G e he]
  have hzero : ∑ e ∈ G.edgeFinset, (2 : ℕ) • g e i = 0 :=
    Finset.sum_eq_zero (fun e _ => by rw [two_nsmul]; exact CharTwo.add_self_eq_zero _)
  rw [hdouble, hzero] at hsumw
  exact zero_ne_one hsumw

/-- **Theorem A with condition (A) as the only smallness hypothesis.** `E0 < lam1` and
`lam2 < lam1` are derived (`small_of_cond`; the gap from `2 ≤ ρ (lam1 - lam2)`), and the lower
bound of the form comes from the degree bound (`signedAdj_low`). -/
theorem theoremA_cond [Nonempty ι] {L : ℕ} {s : Labeling ι → ι → Bool}
    (hs : IsSpectralDecoder G L s) {c : Labeling ι} {v : ι → ℝ} {lam1 lam2 Delta mu : ℝ}
    (hv1 : v ⬝ᵥ v = 1) (hv : (signedAdj G c).mulVec v = lam1 • v) (hlam : 0 < lam1)
    (hdeg : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta)
    (htop : ∀ x : ι → ℝ, qf (signedAdj G c) x
      ≤ lam1 * (v ⬝ᵥ x) ^ 2 + lam2 * (x ⬝ᵥ x - (v ⬝ᵥ x) ^ 2))
    (hflat : ∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu)
    {ρ eps0 : ℝ} (hρ1 : 1 ≤ ρ * lam1) (hρ2 : 2 ≤ ρ * (lam1 - lam2)) (hρ : 0 ≤ ρ)
    (heps : 0 < eps0)
    (hcond : ((univ.filter (fun i => v i ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + 2 * L + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu)) / eps0 ^ 2)
        ≤ (Fintype.card ι : ℝ) / 20) :
    LGood G L s c := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hD : 0 ≤ Delta :=
    le_trans (Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)) (hdeg i0)
  have hmu : 0 ≤ mu := le_trans (mass_nonneg ∅ v) (hflat ∅ (by simp))
  have hgap : lam2 < lam1 := by
    by_contra h
    have : lam1 - lam2 ≤ 0 := by linarith [not_lt.1 h]
    nlinarith
  have : Nonempty ι := ⟨i0⟩
  exact theoremA G hs
    { symm := signedAdj_symm G c, unit := hv1, eig := hv, pos := hlam, gap := hgap, deg := hD,
      low := signedAdj_low G c Delta hdeg, top := htop, flat := hflat,
      small := small_of_cond hv1 hlam hD hmu hρ1 hρ heps hcond } hρ1 hρ2 hρ heps hcond

end Graph

end SP360

#print axioms SP360.lemma0
#print axioms SP360.theoremA_core
#print axioms SP360.theoremA_ends
#print axioms SP360.theoremA
#print axioms SP360.theoremA_cond
#print axioms SP360.signedAdj_low
#print axioms SP360.exists_maximiser
#print axioms SP360.eqDecoder_spectral
#print axioms SP360.eqDecoder_equivariant
#print axioms SP360.theoremA_eqDecoder
#print axioms SP360.prop1
#print axioms SP360.small_of_cond

-- ===== END OF VERBATIM COPY OF 360 DecoderQ2.lean =====

/-! # Project 361: new material (below the verbatim copy)

T2 for `q = 2`: edge labelings `(Z/2)^E`, Xiao's (4.1) and (4.2) for the decoder `eqDecoder`.
T3 for `q = 2`: if at least `(1 - δS) 2^m` edge labelings satisfy the hypotheses of
`theoremA_cond`, then at least `(1 - δS) 2^m` are `L`-good (Theorem A is deterministic). -/

open Finset Matrix

private theorem wm__gh_jkivilin_ebd82a5a_4 : True := trivial

noncomputable section

namespace SP361A

open SP360

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem choose_congr {α : Type} {p p' : α → Prop} (h : p = p') (hp : ∃ x, p x)
    (hp' : ∃ x, p' x) : Classical.choose hp = Classical.choose hp' := by
  subst h; rfl

/-- `Bool → Z/2`. -/
def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem b2z_xor (u v : Bool) : b2z (xor u v) = b2z u + b2z v := by
  cases u <;> cases v <;> decide

theorem b2z_decide (z : ZMod 2) : b2z (decide (z = 1)) = z := by
  revert z; decide

theorem decide_add (u v : ZMod 2) :
    decide (u + v = 1) = xor (decide (u = 1)) (decide (v = 1)) := by
  revert u v; decide

theorem b2z_sub_ne (u v k : Bool) : (b2z u - b2z v ≠ b2z k) ↔ (xor u v ≠ k) := by
  cases u <;> cases v <;> cases k <;> decide

theorem ne_zero_iff_eq_one (z : ZMod 2) : z ≠ 0 ↔ z = 1 := by
  revert z; decide

section Edge2

variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Edge labelings over `Z/2`, `(Z/2)^E`. -/
abbrev ELab2 := G.edgeSet → ZMod 2

/-- The `Labeling` of an edge labeling: `true` on the edges with value `1`, `false` elsewhere. -/
def toLab (x : ELab2 G) : Labeling ι := fun e =>
  if h : e ∈ G.edgeSet then decide (x ⟨e, h⟩ = 1) else false

/-- The edge labeling of a `Labeling`: its values on the edges. -/
def ofLab (c : Labeling ι) : ELab2 G := fun e => b2z (c e.1)

theorem toLab_edge (x : ELab2 G) (e : G.edgeSet) : toLab G x e.1 = decide (x e = 1) := by
  unfold toLab; rw [dif_pos e.2]

theorem ofLab_toLab (x : ELab2 G) : ofLab G (toLab G x) = x := by
  funext e
  unfold ofLab
  rw [toLab_edge, b2z_decide]

theorem toLab_ofLab_edge (c : Labeling ι) (e : G.edgeSet) : toLab G (ofLab G c) e.1 = c e.1 := by
  rw [toLab_edge]; unfold ofLab b2z; cases c e.1 <;> decide

theorem toLab_ofLab {c : Labeling ι} (hoff : ∀ e, e ∉ G.edgeSet → c e = false) :
    toLab G (ofLab G c) = c := by
  funext e
  by_cases h : e ∈ G.edgeSet
  · exact toLab_ofLab_edge G c ⟨e, h⟩
  · unfold toLab; rw [dif_neg h, hoff e h]

/-- **T2 (i), q = 2.** Edge labelings are in bijection with the labelings that vanish off the
edges. -/
def elabEquiv2 : ELab2 G ≃ {c : Labeling ι // ∀ e, e ∉ G.edgeSet → c e = false} where
  toFun x := ⟨toLab G x, fun e h => by unfold toLab; rw [dif_neg h]⟩
  invFun c := ofLab G c.1
  left_inv x := ofLab_toLab G x
  right_inv c := Subtype.ext (toLab_ofLab G c.2)

/-- **T2 (ii), q = 2.** There are `2^m` edge labelings. -/
theorem card_ELab2 : Fintype.card (ELab2 G) = 2 ^ G.edgeFinset.card := by
  rw [Fintype.card_fun, ZMod.card, SimpleGraph.edgeFinset_card]

theorem toLab_add (x a : ELab2 G) : toLab G (x + a) = addLab (toLab G x) (toLab G a) := by
  funext e
  unfold addLab toLab
  by_cases h : e ∈ G.edgeSet
  · rw [dif_pos h, dif_pos h, dif_pos h, Pi.add_apply, decide_add]
  · rw [dif_neg h, dif_neg h, dif_neg h]; rfl

/-- The support of an edge labeling. -/
def esupp2 (a : ELab2 G) : Finset G.edgeSet := univ.filter (fun e => a e ≠ 0)

theorem edgeEq_toLab_ofLab (c : Labeling ι) : EdgeEq G (toLab G (ofLab G c)) c :=
  fun i j h => toLab_ofLab_edge G c ⟨s(i, j), G.mem_edgeSet.2 h⟩

/-- **T2 (iv), q = 2.** The support of `toLab a` has as many edges as the support of `a`. -/
theorem supp_toLab (a : ELab2 G) : (supp G (toLab G a)).card = (esupp2 G a).card := by
  classical
  symm
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    have hne : a e ≠ 0 := (Finset.mem_filter.1 he).2
    unfold supp
    refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 e.2, ?_⟩
    rw [toLab_edge]
    exact decide_eq_true ((ne_zero_iff_eq_one _).1 hne)
  · intro e1 _ e2 _ h; exact Subtype.ext h
  · intro e he
    unfold supp at he
    obtain ⟨hE, htrue⟩ := Finset.mem_filter.1 he
    have hE' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.1 hE
    refine ⟨⟨e, hE'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have := toLab_edge G a ⟨e, hE'⟩
    rw [htrue] at this
    exact (ne_zero_iff_eq_one _).2 (of_decide_eq_true this.symm)

theorem supp_edge_congr {a a' : Labeling ι} (h : EdgeEq G a a') : supp G a = supp G a' := by
  unfold supp
  ext e
  simp only [Finset.mem_filter]
  induction e using Sym2.ind with
  | _ i j =>
    constructor
    · rintro ⟨he, ha⟩
      have hadj : G.Adj i j := G.mem_edgeSet.1 (SimpleGraph.mem_edgeFinset.1 he)
      exact ⟨he, by rw [← h i j hadj]; exact ha⟩
    · rintro ⟨he, ha⟩
      have hadj : G.Adj i j := G.mem_edgeSet.1 (SimpleGraph.mem_edgeFinset.1 he)
      exact ⟨he, by rw [h i j hadj]; exact ha⟩

/-- **T2 (iv), q = 2.** -/
theorem esupp2_ofLab (a : Labeling ι) : (esupp2 G (ofLab G a)).card = (supp G a).card := by
  rw [← supp_toLab G, supp_edge_congr G (edgeEq_toLab_ofLab G a)]

/-- **T2 (iii), q = 2.** The decoder depends only on the values on the edges. -/
theorem eqDecoder_edge_congr [Nonempty ι] (L : ℕ) {c c' : Labeling ι} (h : EdgeEq G c c') :
    eqDecoder G L c = eqDecoder G L c' := by
  have hq : Quotient.mk (gaugeSetoid G) c = Quotient.mk (gaugeSetoid G) c' :=
    Quotient.sound (show (gaugeSetoid G).r _ _ from
      ⟨fun _ => false, fun i j hadj => by rw [← h i j hadj]; simp [addLab]⟩)
  have hg : gaugeOf G c = gaugeOf G c' := by
    unfold gaugeOf
    apply choose_congr
    funext g
    apply propext
    rw [hq]
    constructor
    · intro hc i j hadj; rw [← h i j hadj]; exact hc i j hadj
    · intro hc i j hadj; rw [h i j hadj]; exact hc i j hadj
  unfold eqDecoder
  rw [hq, hg]

/-- **T2 (iii), q = 2.** `L`-goodness depends only on the values on the edges. -/
theorem LGood_edge_congr [Nonempty ι] (L : ℕ) {c c' : Labeling ι} (h : EdgeEq G c c') :
    LGood G L (eqDecoder G L) c ↔ LGood G L (eqDecoder G L) c' := by
  have key : ∀ a : Labeling ι, eqDecoder G L (addLab c a) = eqDecoder G L (addLab c' a) :=
    fun a => eqDecoder_edge_congr G L (fun i j hadj => by simp only [addLab]; rw [h i j hadj])
  unfold LGood
  simp only [key, eqDecoder_edge_congr G L h]

/-- The coboundary `B^T g` over `Z/2`: `g_i + g_j` on the edge `{i, j}`. -/
def cob2 (g : ι → ZMod 2) : ELab2 G := fun e =>
  Sym2.lift ⟨fun i j => g i + g j, fun i j => add_comm _ _⟩ e.1

theorem edgeEq_toLab_cob2 (g : ι → ZMod 2) :
    EdgeEq G (toLab G (cob2 G g)) (gauge (fun i => decide (g i = 1))) := by
  intro i j hadj
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_5
  rw [toLab_edge G (cob2 G g) ⟨s(i, j), G.mem_edgeSet.2 hadj⟩, gauge_mk]
  show decide (g i + g j = 1) = _
  rw [decide_add]

/-- Xiao's (4.1) over `Z/2`. -/
def XEquiv2 (s : ELab2 G → ι → ZMod 2) : Prop :=
  ∀ (x : ELab2 G) (g : ι → ZMod 2), ∃ t : ZMod 2, ∀ i, s (x + cob2 G g) i = s x i + g i + t

open Classical in
/-- Xiao's (4.2) over `Z/2`. -/
def XGood2 (L : ℕ) (s : ELab2 G → ι → ZMod 2) (x : ELab2 G) : Prop :=
  ∀ a : ELab2 G, (esupp2 G a).card ≤ L → ∃ t : ZMod 2,
    ((univ.filter (fun i => s (x + a) i - s x i ≠ t)).card : ℝ) ≤ (Fintype.card ι : ℝ) / 20

/-- The decoder on `(Z/2)^E` induced by `eqDecoder`. -/
def edgeDecoder2 [Nonempty ι] (L : ℕ) : ELab2 G → ι → ZMod 2 :=
  fun x i => b2z (eqDecoder G L (toLab G x) i)

/-- **T2, q = 2: Xiao's (4.1)** for the induced decoder on a connected graph. -/
theorem edgeDecoder2_equivariant [Nonempty ι] (hG : G.Connected) (L : ℕ) :
    XEquiv2 G (edgeDecoder2 G L) := by
  intro x g
  obtain ⟨k, hk⟩ := eqDecoder_equivariant G hG L (toLab G x) (fun i => decide (g i = 1))
  refine ⟨b2z k, fun i => ?_⟩
  have h1 : eqDecoder G L (toLab G (x + cob2 G g))
      = eqDecoder G L (addLab (toLab G x) (gauge (fun i => decide (g i = 1)))) := by
    rw [toLab_add]
    apply eqDecoder_edge_congr
    intro i j hadj
    simp only [addLab]
    rw [edgeEq_toLab_cob2 G g i j hadj]
  unfold edgeDecoder2
  rw [h1, hk i, b2z_xor, b2z_xor, b2z_decide]

/-- **T2, q = 2: Xiao's (4.2)** for the induced decoder is `LGood` of the `Labeling`. -/
theorem XGood2_iff [Nonempty ι] (L : ℕ) (x : ELab2 G) :
    XGood2 G L (edgeDecoder2 G L) x ↔ LGood G L (eqDecoder G L) (toLab G x) := by
  constructor
  · intro hx a hsupp
    have hcard : (esupp2 G (ofLab G a)).card ≤ L := by rw [esupp2_ofLab]; exact hsupp
    obtain ⟨t, ht⟩ := hx (ofLab G a) hcard
    refine ⟨decide (t = 1), ?_⟩
    have hdec : ∀ i, edgeDecoder2 G L (x + ofLab G a) i
        = b2z (eqDecoder G L (addLab (toLab G x) a) i) := by
      intro i
      unfold edgeDecoder2
      rw [toLab_add, eqDecoder_edge_congr G L (c := addLab (toLab G x) (toLab G (ofLab G a)))
        (c' := addLab (toLab G x) a)
        (fun i j hadj => by simp only [addLab]; rw [edgeEq_toLab_ofLab G a i j hadj])]
    have hset : univ.filter (fun i => xor (eqDecoder G L (addLab (toLab G x) a) i)
          (eqDecoder G L (toLab G x) i) ≠ decide (t = 1))
        = univ.filter (fun i => edgeDecoder2 G L (x + ofLab G a) i - edgeDecoder2 G L x i ≠ t) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdec i, ← b2z_sub_ne, b2z_decide]
      rfl
    rw [hset]
    exact ht
  · intro hx a ha
    obtain ⟨k, hk⟩ := hx (toLab G a) (by rw [supp_toLab]; exact ha)
    refine ⟨b2z k, ?_⟩
    have hset : univ.filter (fun i => edgeDecoder2 G L (x + a) i - edgeDecoder2 G L x i ≠ b2z k)
        = univ.filter (fun i => xor (eqDecoder G L (addLab (toLab G x) (toLab G a)) i)
          (eqDecoder G L (toLab G x) i) ≠ k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold edgeDecoder2
      rw [toLab_add, b2z_sub_ne]
    rw [hset]
    exact hk

/-- The hypotheses of `theoremA_cond` for one labeling, for some choice of its parameters. -/
def HypA (L : ℕ) (c : Labeling ι) : Prop :=
  ∃ (v : ι → ℝ) (lam1 lam2 Delta mu ρ eps0 : ℝ),
    v ⬝ᵥ v = 1 ∧ (signedAdj G c).mulVec v = lam1 • v ∧ 0 < lam1 ∧
    (∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) ≤ Delta) ∧
    (∀ x : ι → ℝ, qf (signedAdj G c) x ≤ lam1 * (v ⬝ᵥ x) ^ 2 + lam2 * (x ⬝ᵥ x - (v ⬝ᵥ x) ^ 2)) ∧
    (∀ K : Finset ι, K.card ≤ 4 * L → mass K v ≤ mu) ∧
    1 ≤ ρ * lam1 ∧ 2 ≤ ρ * (lam1 - lam2) ∧ 0 ≤ ρ ∧ 0 < eps0 ∧
    ((univ.filter (fun i => v i ^ 2 * (Fintype.card ι : ℝ) < eps0 ^ 2)).card : ℝ)
        + 2 * L + 2 * ((Fintype.card ι : ℝ) * (ρ * ((2 * lam1 + Delta) * mu)) / eps0 ^ 2)
        ≤ (Fintype.card ι : ℝ) / 20

private theorem wm__gh_jkivilin_ebd82a5a_5 : True := trivial

theorem good_of_HypA [Nonempty ι] {L : ℕ} {c : Labeling ι} (hc : HypA G L c) :
    LGood G L (eqDecoder G L) c := by
  obtain ⟨v, lam1, lam2, Delta, mu, ρ, eps0, hv1, hv, hlam, hdeg, htop, hflat, hρ1, hρ2, hρ,
    heps, hcond⟩ := hc
  exact theoremA_cond G (eqDecoder_spectral G L) hv1 hv hlam hdeg htop hflat hρ1 hρ2 hρ heps hcond

open Classical in
/-- **T3, q = 2.** If at least `(1 - δS) 2^m` edge labelings satisfy the hypotheses of
`theoremA_cond`, then at least `(1 - δS) 2^m` edge labelings are `L`-good (Xiao (4.2)) for the
induced decoder; on a connected graph the decoder is equivariant (Xiao (4.1)). With `δS ≤ 1/2`
this is the premise of Xiao's Lemma 4.2 for `q = 2`. -/
theorem premise_lemma42_q2 [Nonempty ι] (hG : G.Connected) (L : ℕ) (Ω : Finset (ELab2 G))
    {δS : ℝ} (hcard : (1 - δS) * (2 : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, HypA G L (toLab G x)) :
    XEquiv2 G (edgeDecoder2 G L) ∧
      (1 - δS) * (2 : ℝ) ^ G.edgeFinset.card
        ≤ ((univ.filter (fun x => XGood2 G L (edgeDecoder2 G L) x)).card : ℝ) := by
  refine ⟨edgeDecoder2_equivariant G hG L, le_trans hcard ?_⟩
  have hsub : Ω ⊆ univ.filter (fun x => XGood2 G L (edgeDecoder2 G L) x) := by
    intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (XGood2_iff G L x).2 (good_of_HypA G (hΩ x hx))⟩
  exact_mod_cast Finset.card_le_card hsub

open Classical in
/-- **T3, q = 2, half form.** If at least half of all edge labelings satisfy the hypotheses of
`theoremA_cond`, at least half are `L`-good for the induced equivariant decoder. -/
theorem premise_lemma42_q2_half [Nonempty ι] (hG : G.Connected) (L : ℕ) (Ω : Finset (ELab2 G))
    (hcard : (Fintype.card (ELab2 G) : ℝ) ≤ 2 * Ω.card)
    (hΩ : ∀ x ∈ Ω, HypA G L (toLab G x)) :
    XEquiv2 G (edgeDecoder2 G L) ∧
      (Fintype.card (ELab2 G) : ℝ)
        ≤ 2 * ((univ.filter (fun x => XGood2 G L (edgeDecoder2 G L) x)).card : ℝ) := by
  have hc : (1 - 1 / 2) * (2 : ℝ) ^ G.edgeFinset.card ≤ Ω.card := by
    rw [card_ELab2] at hcard; push_cast at hcard; linarith
  obtain ⟨h1, h2⟩ := premise_lemma42_q2 G hG L Ω hc hΩ
  refine ⟨h1, ?_⟩
  rw [card_ELab2]; push_cast; linarith

end Edge2

end SP361A

end

#print axioms SP361A.card_ELab2
#print axioms SP361A.supp_toLab
#print axioms SP361A.esupp2_ofLab
#print axioms SP361A.eqDecoder_edge_congr
#print axioms SP361A.LGood_edge_congr
#print axioms SP361A.edgeDecoder2_equivariant
#print axioms SP361A.XGood2_iff
#print axioms SP361A.good_of_HypA
#print axioms SP361A.premise_lemma42_q2
#print axioms SP361A.premise_lemma42_q2_half

-- ===== END OF VERBATIM COPY OF 361 TheoremACor.lean =====

/-!
# SP362 T8 (q = 2): Tseitin local evaluation from the 361 premise

Everything above the marker line is a verbatim copy of side-project361_workdir/lean/TheoremACor.lean
(sha256 16835454c40eba1c8856fb285ebdb72411f642df7f6911abc2ba1d21051c7f75), unchanged. Below the
marker: a copy of side-project362_workdir/lean/Lemma42.lean without its import line and without
its `#print axioms` block (source sha256 9c771e978ac55c4adabb6668dc432d2142db2daa4c4d25433ae2a989ec5db1de), then the bridge `SP362B2`.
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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_6
def cobRange : AddSubgroup (ELab G q) := (cobHom G q o).range

private theorem wm__gh_jkivilin_ebd82a5a_6 : True := trivial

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
  obtain ⟨k, -, hk⟩ := mem_image.1 hm
  exact ⟨k, hk.symm⟩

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_7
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

private theorem wm__gh_jkivilin_ebd82a5a_7 : True := trivial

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
    ep q ω (a + b) = ep q ω a * ep q ω b := pow_val_add q hω.pow_eq_one a b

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

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_8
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

private theorem wm__gh_jkivilin_ebd82a5a_8 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_9
private theorem wm__gh_jkivilin_ebd82a5a_9 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_10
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

private theorem wm__gh_jkivilin_ebd82a5a_10 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_11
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

private theorem wm__gh_jkivilin_ebd82a5a_11 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp362/lean/TseitinLocalEvalQ2.lean · wm__gh_jkivilin_ebd82a5a_12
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


/-! ## T8 (q = 2): the premise of 361 (Theorem A) feeds Lemma 4.2 -/

namespace SP362B2

variable {ι : Type} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

private theorem wm__gh_jkivilin_ebd82a5a_12 : True := trivial

theorem zmod2_add_eq_sub : ∀ a b : ZMod 2, a + b = a - b := by decide

/-- Over `Z/2`, 361's coboundary `g_i + g_j` is `g_tail - g_head` for every orientation. -/
theorem cob2_eq (o : SP362.Orient ι) (g : ι → ZMod 2) : SP361A.cob2 G g = SP362.cob G 2 o g := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ i j =>
    show g i + g j = (if o.r i j then g i - g j else g j - g i)
    split_ifs
    · exact zmod2_add_eq_sub _ _
    · rw [add_comm]; exact zmod2_add_eq_sub _ _

theorem XEquiv_iff (o : SP362.Orient ι) (s : SP361A.ELab2 G → ι → ZMod 2) :
    SP361A.XEquiv2 G s ↔ SP362.XEquiv G 2 o s := by
  unfold SP361A.XEquiv2 SP362.XEquiv
  simp only [cob2_eq G o]

theorem XGood_iff (L : ℕ) (s : SP361A.ELab2 G → ι → ZMod 2) (x : SP361A.ELab2 G) :
    SP361A.XGood2 G L s x ↔ SP362.XGood G 2 L s x := by
  unfold SP361A.XGood2 SP362.XGood SP361A.esupp2 SP362.esupp
  simp only [ne_eq]

open Classical in
/-- **T8, q = 2.** The hypotheses of 361's `premise_lemma42_q2_half` (`HypA` on at least half of
all edge labelings) give, for any orientation, every `D` with `2 ≤ D ≤ L` and maximum degree at
most `D`, a local evaluation of the Tseitin CNF (any charge) through degree `D` with
`dim U ≥ dim V / 2`, over any field with an element of order `2`. -/
theorem tseitin_local_eval_q2 (o : SP362.Orient ι) (hG : G.Connected)
    (hn : 2 ≤ Fintype.card ι) (L : ℕ) (Ω : Finset (SP361A.ELab2 G))
    (hcard : (Fintype.card (SP361A.ELab2 G) : ℝ) ≤ 2 * Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361A.HypA G L (SP361A.toLab G x))
    {K : Type} [Field K] {ω : K} (hω : IsPrimitiveRoot ω 2) (β : ι → ZMod 2) {D : ℕ}
    (hDL : D ≤ L) (hqD : 2 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) :
    ∃ E : SP362.LocalEval K (SP362.Omega G 2 o → K) (SP362.tseitin G 2 o β) D,
      0 < Module.finrank K (SP362.Omega G 2 o → K) ∧
      Module.finrank K (SP362.Omega G 2 o → K) ≤ 2 * Module.finrank K E.U := by
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hE, hH⟩ := SP361A.premise_lemma42_q2_half G hG L Ω hcard hΩ
  refine SP362.lemma42 hn hω β ((XEquiv_iff G o _).1 hE) hDL hqD hdeg ?_
  have hf : (univ.filter (fun x => SP361A.XGood2 G L (SP361A.edgeDecoder2 G L) x))
      = (univ.filter (fun x => SP362.XGood G 2 L (SP361A.edgeDecoder2 G L) x)) := by
    ext x; simp only [mem_filter, mem_univ, true_and, XGood_iff]
  rw [← hf]
  exact hH

end SP362B2

#print axioms SP362.lemma42
#print axioms SP362.lemma42_charP
#print axioms SP362B2.cob2_eq
#print axioms SP362B2.XEquiv_iff
#print axioms SP362B2.XGood_iff
#print axioms SP362B2.tseitin_local_eval_q2

-- End of pathfinding/sp362/lean/TseitinLocalEvalQ2.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_ebd82a5a
