import Mathlib

/-
  pathfinding/sp363/lean/ChainTseitinQ2.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_6f439862.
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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_1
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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_2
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

private theorem wm__gh_jkivilin_6f439862_2 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_3
def gauge (g : ι → Bool) : Labeling ι :=
  Sym2.lift ⟨fun i j => xor (g i) (g j), fun i j => Bool.xor_comm _ _⟩

@[simp] theorem gauge_mk (g : ι → Bool) (i j : ι) : gauge g s(i, j) = xor (g i) (g j) := rfl

/-- `D_g w`: flip the sign of the coordinates with `g i = true`. -/
def flip (g : ι → Bool) (w : ι → ℝ) : ι → ℝ := fun i => sgn (g i) * w i

private theorem wm__gh_jkivilin_6f439862_3 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_4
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

private theorem wm__gh_jkivilin_6f439862_4 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_5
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

private theorem wm__gh_jkivilin_6f439862_5 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_6
def cobRange : AddSubgroup (ELab G q) := (cobHom G q o).range

private theorem wm__gh_jkivilin_6f439862_6 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_7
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

private theorem wm__gh_jkivilin_6f439862_7 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_8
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

private theorem wm__gh_jkivilin_6f439862_8 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_9
private theorem wm__gh_jkivilin_6f439862_9 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_10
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

private theorem wm__gh_jkivilin_6f439862_10 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_11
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

private theorem wm__gh_jkivilin_6f439862_11 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_12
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

private theorem wm__gh_jkivilin_6f439862_12 : True := trivial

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
-- ===== END OF VERBATIM COPY OF 362 TseitinLocalEvalQ2.lean (sha256 681b59077e9658b6055a9a464b414b29c468be290a082019634e79866e16d97a). Everything below is SP363. =====

/-! # SP363: Xiao's Proposition 3.2 (the body of `lean/Prop32.lean` after its 362 block, unchanged)
and the chain from 361/362's spectral hypotheses (q = 2) to the size bound. -/

set_option linter.deprecated false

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_13

private theorem wm__gh_jkivilin_6f439862_13 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_14
      (Step.cut xv (neg xv) xv [] [] (by simp) (by simp) (Eqv.symm (Eqv.single _))
        (Eqv.symm (Eqv.single _)) (Eqv.refl _))
  last := ⟨bot, rfl, Eqv.refl _⟩

private theorem wm__gh_jkivilin_6f439862_14 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_15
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

private theorem wm__gh_jkivilin_6f439862_15 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_16
  exact_mod_cast h

section MG

variable {T : Var → Module.End K V} {U : Submodule K V} {a : ℕ} (mg : MinGrowth T U a)

/-- `Z = 𝓜W`. -/
abbrev MinGrowth.Z : Submodule K V := wspan T a mg.W

private theorem wm__gh_jkivilin_6f439862_16 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_17
  finrank K (Z.map (FP T g P))

/-- On a vector with set-dependence through `deg P + deg g_i`, `F_P` is the paper's
`u ↦ (P(T) G_i u)_i`. -/
theorem FP_apply_Z {T : Var → Module.End K V} {n : ℕ} {u : V} (hu : SetDepAt T n u) {ι : Type}
    (g : ι → MvPolynomial Var K) (P : MvPolynomial Var K)
    (hd : ∀ i, P.totalDegree + (g i).totalDegree ≤ n) (i : ι) :
    FP T g P u i = polyOp canonOrd T P (polyOp canonOrd T (g i) u) :=
  (polyOp_mul_apply hu (hd i)).symm

private theorem wm__gh_jkivilin_6f439862_17 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_18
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

private theorem wm__gh_jkivilin_6f439862_18 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_19
  · rintro ⟨Y, rfl | ⟨_, ⟨x, hx, rfl⟩, hY⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, hx, Y, hY, rfl⟩
  · rintro (rfl | ⟨x, hx, Y, hY, rfl⟩)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨Y, Or.inr ⟨_, ⟨x, hx, rfl⟩, hY⟩, rfl⟩

private theorem wm__gh_jkivilin_6f439862_19 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_20

private theorem wm__gh_jkivilin_6f439862_20 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_21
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

private theorem wm__gh_jkivilin_6f439862_21 : True := trivial

theorem eval_list_sum_bool (l : List (MvPolynomial Var K)) (h : ∀ g ∈ l, IsBool g)
    (x : Var → K) (hx : IsCube x) : ∃ n : ℕ, MvPolynomial.eval x l.sum = n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons g l ih =>
    obtain ⟨n, hn⟩ := ih (fun g' hg' => h g' (by simp [hg']))
    rw [List.sum_cons, map_add, hn]
    rcases h g (by simp) x hx with h' | h'
    · exact ⟨n, by rw [h', zero_add]⟩
    · exact ⟨n + 1, by rw [h']; push_cast; ring⟩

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_22

private theorem wm__gh_jkivilin_6f439862_22 : True := trivial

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

/-- `B_A` for this setting. -/
abbrev Setup.B [CharP K p] (X : Fm p (Var ⊕ Fr)) : MvPolynomial Var K :=
  Bpoly (Phi p st.mg st.t) X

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_23

private theorem wm__gh_jkivilin_6f439862_23 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_24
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

private theorem wm__gh_jkivilin_6f439862_24 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp363/lean/ChainTseitinQ2.lean · wm__gh_jkivilin_6f439862_25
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

/-! ## S8. The chain for `q = 2`: spectral hypotheses ⇒ size bound

Conditional on 361's hypotheses `HypA` on at least half of all edge labelings (not proved here or
in 360–362). With `D = L`, `K = \overline{F_p}` for an odd prime `p`. The total charge is not
needed for the proof; with an even total charge the formula is satisfiable on a connected graph and
has no refutation, so the statement is interesting only for an odd total charge. -/

namespace SP363C2

open SP362 SP363 Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The clauses of the Tseitin CNF have width at most `max q Δ` when all degrees are at most
`Δ` (`q ≥ 2`). -/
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

variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- **Chain, `q = 2`, any maximum degree `Δ`.** Under 361's hypotheses `HypA` on at least half
of all edge labelings, every refutation of depth at most `d ≥ 1` and size `S` of the Tseitin CNF
(any charge) satisfies `L < max(100 (p+1) a, a + max 2 Δ)`, `a = ((p−1)⌈4 log(4S+4)⌉)^d`, for
every odd prime `p`. -/
theorem chain (o : SP362.Orient ι) (hG : G.Connected) (hn : 2 ≤ Fintype.card ι) (L : ℕ)
    (Ω : Finset (SP361A.ELab2 G))
    (hcard : (Fintype.card (SP361A.ELab2 G) : ℝ) ≤ 2 * Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361A.HypA G L (SP361A.toLab G x))
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (β : ι → ZMod 2) {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) {Fr : Type}
    (R : SP363.Refutation p (SP362.tseitin G 2 o β) Fr) (d : ℕ) (hd : 1 ≤ d)
    (hdepth : R.depth ≤ d) :
    L < max (100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d)
      (((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d + max 2 Δ) := by
  by_cases hL : 2 ≤ L ∧ Δ ≤ L
  · have : CharP (AlgebraicClosure (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
    have hω : IsPrimitiveRoot (-1 : AlgebraicClosure (ZMod p)) 2 := IsPrimitiveRoot.neg_one p hp2
    obtain ⟨E, hV, hU⟩ := SP362B2.tseitin_local_eval_q2 G o hG hn L Ω hcard hΩ hω β
      (le_refl L) hL.1 (fun v => (hΔ v).trans hL.2)
    exact prop32_width p (max 2 Δ) (tseitin_width G 2 o β le_rfl hΔ) E hV hU R d hd hdepth
  · have : L < max 2 Δ := by
      rw [not_and_or] at hL
      rcases hL with h | h
      · exact lt_of_lt_of_le (Nat.lt_of_not_le h) (le_max_left _ _)
      · exact lt_of_lt_of_le (Nat.lt_of_not_le h) (le_max_right _ _)
    exact lt_of_lt_of_le (lt_of_lt_of_le this (Nat.le_add_left _ _)) (le_max_right _ _)

/-- **Chain, `q = 2`, maximum degree at most `3`: the paper's bound.** Under 361's hypotheses
`HypA` on at least half of all edge labelings, every refutation of depth at most `d ≥ 1` and size
`S` of the Tseitin CNF satisfies `L < 100 (p + 1) ((p − 1) ⌈4 log(4S + 4)⌉)^d` for every odd
prime `p`. -/
theorem chain_deg3 (o : SP362.Orient ι) (hG : G.Connected) (hn : 2 ≤ Fintype.card ι) (L : ℕ)
    (Ω : Finset (SP361A.ELab2 G))
    (hcard : (Fintype.card (SP361A.ELab2 G) : ℝ) ≤ 2 * Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361A.HypA G L (SP361A.toLab G x))
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (β : ι → ZMod 2) (hΔ : ∀ v, G.degree v ≤ 3)
    {Fr : Type} (R : SP363.Refutation p (SP362.tseitin G 2 o β) Fr) (d : ℕ) (hd : 1 ≤ d)
    (hdepth : R.depth ≤ d) :
    L < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
  have hp := (Fact.out : p.Prime).two_le
  have ha1 : 1 ≤ ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (tPar_pos R.size))
  by_cases hL : 3 ≤ L
  · have : CharP (AlgebraicClosure (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
    have hω : IsPrimitiveRoot (-1 : AlgebraicClosure (ZMod p)) 2 := IsPrimitiveRoot.neg_one p hp2
    obtain ⟨E, hV, hU⟩ := SP362B2.tseitin_local_eval_q2 G o hG hn L Ω hcard hΩ hω β
      (le_refl L) (by omega) (fun v => (hΔ v).trans hL)
    exact prop32 p (fun C hC => (tseitin_width G 2 o β le_rfl hΔ C hC).trans (by simp)) E hV hU
      R d hd hdepth
  · have h300 : 3 ≤ 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d := by
      nlinarith
    omega

end SP363C2

#print axioms SP363C2.tseitin_width
#print axioms SP363C2.chain
#print axioms SP363C2.chain_deg3

-- End of pathfinding/sp363/lean/ChainTseitinQ2.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_6f439862
