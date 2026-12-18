import Mathlib

/-
  pathfinding/sp361/lean/TheoremACor.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_a85f0bb8.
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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp361/lean/TheoremACor.lean · wm__gh_jkivilin_a85f0bb8_1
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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp361/lean/TheoremACor.lean · wm__gh_jkivilin_a85f0bb8_2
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

private theorem wm__gh_jkivilin_a85f0bb8_2 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp361/lean/TheoremACor.lean · wm__gh_jkivilin_a85f0bb8_3
def gauge (g : ι → Bool) : Labeling ι :=
  Sym2.lift ⟨fun i j => xor (g i) (g j), fun i j => Bool.xor_comm _ _⟩

@[simp] theorem gauge_mk (g : ι → Bool) (i j : ι) : gauge g s(i, j) = xor (g i) (g j) := rfl

/-- `D_g w`: flip the sign of the coordinates with `g i = true`. -/
def flip (g : ι → Bool) (w : ι → ℝ) : ι → ℝ := fun i => sgn (g i) * w i

private theorem wm__gh_jkivilin_a85f0bb8_3 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp361/lean/TheoremACor.lean · wm__gh_jkivilin_a85f0bb8_4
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

private theorem wm__gh_jkivilin_a85f0bb8_4 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp361/lean/TheoremACor.lean · wm__gh_jkivilin_a85f0bb8_5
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

private theorem wm__gh_jkivilin_a85f0bb8_5 : True := trivial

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

-- End of pathfinding/sp361/lean/TheoremACor.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_a85f0bb8
