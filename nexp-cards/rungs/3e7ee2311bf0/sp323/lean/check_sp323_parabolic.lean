import Mathlib

/-
  nexp-cards/rungs/3e7ee2311bf0/sp323/lean/check_sp323_parabolic.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_53475ae9.
-/

/-!
# sp323: images of `G = {(x, y, x ∧ y)}` under maps that fix the `z`-axis, and the class K3

`V = F₂ⁿ × F₂ⁿ × F₂ⁿ`; the bitwise AND is the pointwise product in `Fin n → ZMod 2`.
`H` hits an image `D(G)` if `H` meets it outside `0`.

* `coset_hits`: if `D` is linear, surjective and maps the `z`-axis `E = {(0, 0, z)}` into itself, then
  every coset `{(x₀, y₀, z) : z}` with `(x₀, y₀) ≠ 0` (`2ⁿ` points, `card_coset`) hits `D(G)`.
  This covers shears, triangular maps and aligned maps `diag(B, B, B)`.
* `shear_lower`: fewer than `2ⁿ` points never hit every shear image `{(x, y, x ∧ y + L(x, y))}`.
* `aligned_one_point`: `(v, 0, 0)` lies in `diag(B, B, B)(G)` for every `B`.
* `affine_plane_hits`: over any field `K`, if `β X 0 = 0`, `β 0 Y = 0` and `β X X = X`, then every
  `K`-linear image of `{(X, Y, β X Y)}` meets the affine plane `{(1, s, t)}`; `k3_affine_plane_hits`
  applies this to the bitwise product written in an `F₂`-basis `B` of `K` (class K3).
* `k3_affine_plane_tight`: for each point `(1, s, t)` some K3 image meets the affine plane only there, so
  no proper subset of the plane hits every K3 image.
-/

namespace SP323

abbrev Vec (n : ℕ) := Fin n → ZMod 2
abbrev V (n : ℕ) := Vec n × Vec n × Vec n

/-- The product graph `G = {(x, y, x ∧ y)}`. -/
def G (n : ℕ) : Set (V n) := {v | v.2.2 = v.1 * v.2.1}

/-- The `z`-axis `E = {(0, 0, z)}`. -/
def E (n : ℕ) : Set (V n) := {v | v.1 = 0 ∧ v.2.1 = 0}

/-- The coset `{(x₀, y₀, z) : z ∈ F₂ⁿ}`. -/
def coset {n : ℕ} (x0 y0 : Vec n) : Finset (V n) := Finset.univ.image fun z => (x0, y0, z)

theorem card_coset {n : ℕ} (x0 y0 : Vec n) : (coset x0 y0).card = 2 ^ n := by
  rw [coset, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  simp

theorem coset_hits {n : ℕ} (D : V n →ₗ[ZMod 2] V n) (hD : Function.Surjective D)
    (hE : ∀ v ∈ E n, D v ∈ E n) {x0 y0 : Vec n} (h0 : (x0, y0) ≠ 0) :
    ∃ g ∈ G n, D g ≠ 0 ∧ D g ∈ coset x0 y0 := by
  obtain ⟨w, hw⟩ := hD (x0, y0, 0)
  set g : V n := (w.1, w.2.1, w.1 * w.2.1) with hg
  have hdiff : g - w ∈ E n := by
    simp [E, g]
  have h2 := hE _ hdiff
  rw [map_sub, hw] at h2
  obtain ⟨h21, h22⟩ := h2
  have e1 : (D g).1 = x0 := by
    have := sub_eq_zero.mp h21
    simpa using this
  have e2 : (D g).2.1 = y0 := by
    have := sub_eq_zero.mp h22
    simpa using this
  refine ⟨g, rfl, ?_, ?_⟩
  · intro hz
    apply h0
    rw [hz] at e1 e2
    rw [← e1, ← e2]
    rfl
  · refine Finset.mem_image.mpr ⟨(D g).2.2, Finset.mem_univ _, ?_⟩
    rw [← e1, ← e2]

/-- The shear `(x, y, z) ↦ (x, y, z + L (x, y))`. -/
def shear {n : ℕ} (L : Vec n × Vec n →ₗ[ZMod 2] Vec n) : V n ≃ₗ[ZMod 2] V n where
  toFun v := (v.1, v.2.1, v.2.2 + L (v.1, v.2.1))
  invFun v := (v.1, v.2.1, v.2.2 - L (v.1, v.2.1))
  map_add' a b := by
    have : ((a + b).1, (a + b).2.1) = (a.1, a.2.1) + (b.1, b.2.1) := rfl
    simp only [this, map_add]
    ext
    · rfl
    · rfl
    · exact add_add_add_comm _ _ _ _
  map_smul' c a := by
    have : ((c • a).1, (c • a).2.1) = c • (a.1, a.2.1) := rfl
    simp only [this, map_smul]
    ext <;> simp [smul_add]
  left_inv v := by simp
  right_inv v := by simp

/-- The linear map `(x, y) ↦ P x + Q y`. -/
def linPQ {n : ℕ} (PQ : Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :
    Vec n × Vec n →ₗ[ZMod 2] Vec n :=
  (Matrix.mulVecLin PQ.1).comp (LinearMap.fst _ _ _) + (Matrix.mulVecLin PQ.2).comp (LinearMap.snd _ _ _)

/-- Evaluation of `(P, Q) ↦ P x + Q y` at a fixed `(x, y)`, as an additive map. -/
def evalPQ {n : ℕ} (x y : Vec n) :
    Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) →+ Vec n where
  toFun PQ := PQ.1.mulVec x + PQ.2.mulVec y
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mulVec]
    abel

/-- A matrix whose `j`-th column is `c` and whose other columns are zero. -/
def colMat {n : ℕ} (j : Fin n) (c : Vec n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i k => if k = j then c i else 0

theorem colMat_mulVec {n : ℕ} (j : Fin n) (c x : Vec n) (hx : x j = 1) : (colMat j c).mulVec x = c := by
  funext i
  simp [colMat, Matrix.mulVec, dotProduct, hx]

theorem ne_zero_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

theorem evalPQ_surjective {n : ℕ} {x y : Vec n} (h : (x, y) ≠ 0) : Function.Surjective (evalPQ x y) := by
  intro c
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy; apply h; rw [hx, hy]; rfl
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    refine ⟨(0, colMat j c), ?_⟩
    simp [evalPQ, colMat_mulVec j c y (ne_zero_eq_one hj)]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    refine ⟨(colMat j c, 0), ?_⟩
    simp [evalPQ, colMat_mulVec j c x (ne_zero_eq_one hj)]

theorem card_fiber_mul {n : ℕ} {x y : Vec n} (h : (x, y) ≠ 0) (c : Vec n) :
    (Finset.univ.filter fun PQ => evalPQ x y PQ = c).card * 2 ^ n =
      Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) := by
  classical
  have hs := evalPQ_surjective h
  have heq : ∀ c', (Finset.univ.filter fun PQ => evalPQ x y PQ = c').card =
      (Finset.univ.filter fun PQ => evalPQ x y PQ = c).card := fun c' =>
    AddMonoidHom.card_fiber_eq_of_mem_range (evalPQ x y) (hs c') (hs c)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := evalPQ x y) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ] at hsum
  rw [hsum]
  simp only [heq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm]
  congr 1
  simp

theorem shear_lower {n : ℕ} (H : Finset (V n)) (hH : H.card < 2 ^ n) :
    ∃ L : Vec n × Vec n →ₗ[ZMod 2] Vec n, ∀ g ∈ G n, shear L g ∈ H → shear L g = 0 := by
  classical
  -- the pairs `(P, Q)` for which the shear image contains the point `h ≠ 0`
  let bad : V n → Finset (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    fun h => if (h.1, h.2.1) = 0 then ∅ else
      Finset.univ.filter fun PQ => evalPQ h.1 h.2.1 PQ = h.2.2 - h.1 * h.2.1
  set N := Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2))
  have hb : ∀ h, (bad h).card * 2 ^ n ≤ N := by
    intro h
    by_cases h0 : (h.1, h.2.1) = 0
    · have : bad h = ∅ := ite_eq_left h0
      rw [this]
      simp
    · have : bad h = Finset.univ.filter fun PQ => evalPQ h.1 h.2.1 PQ = h.2.2 - h.1 * h.2.1 :=
        ite_eq_right h0
      rw [this]
      exact (card_fiber_mul h0 _).le
  have hU : (H.biUnion bad).card < N := by
    have h1 : (H.biUnion bad).card * 2 ^ n ≤ H.card * N := by
      calc (H.biUnion bad).card * 2 ^ n ≤ (∑ h ∈ H, (bad h).card) * 2 ^ n :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ h ∈ H, (bad h).card * 2 ^ n := Finset.sum_mul _ _ _
        _ ≤ ∑ _h ∈ H, N := Finset.sum_le_sum fun h _ => hb h
        _ = H.card * N := by simp
    have hN : 0 < N := Fintype.card_pos
    by_contra hcon
    push Not at hcon
    have : N * 2 ^ n ≤ H.card * N := le_trans (Nat.mul_le_mul_right _ hcon) h1
    rw [mul_comm] at this
    exact absurd (Nat.le_of_mul_le_mul_right this hN) (not_le.mpr hH)
  obtain ⟨PQ, -, hPQ⟩ : ∃ PQ ∈ Finset.univ, PQ ∉ H.biUnion bad := by
    by_contra hcon
    push Not at hcon
    have : Finset.univ ⊆ H.biUnion bad := fun a ha => hcon a ha
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    omega
  refine ⟨linPQ PQ, fun g hg hmem => ?_⟩
  by_contra hne
  apply hPQ
  refine Finset.mem_biUnion.mpr ⟨_, hmem, ?_⟩
  have hgz : g.2.2 = g.1 * g.2.1 := hg
  have hxy : (g.1, g.2.1) ≠ 0 := by
    intro h0
    apply hne
    have h1 : g.1 = 0 := congrArg Prod.fst h0
    have h2 : g.2.1 = 0 := congrArg Prod.snd h0
    have h3 : linPQ PQ (g.1, g.2.1) = 0 := by rw [h0]; exact map_zero _
    have : shear (linPQ PQ) g = (g.1, g.2.1, g.2.2 + linPQ PQ (g.1, g.2.1)) := rfl
    rw [this, h3, hgz, h1, h2]
    simp
  have hs1 : (shear (linPQ PQ) g).1 = g.1 := rfl
  have hs2 : (shear (linPQ PQ) g).2.1 = g.2.1 := rfl
  have hs3 : (shear (linPQ PQ) g).2.2 = g.2.2 + linPQ PQ (g.1, g.2.1) := rfl
  have hbad : bad (shear (linPQ PQ) g) = Finset.univ.filter fun PQ' =>
      evalPQ g.1 g.2.1 PQ' = (shear (linPQ PQ) g).2.2 - g.1 * g.2.1 := by
    have := hxy
    rw [← hs1, ← hs2] at this
    simp only [bad]
    rw [ite_eq_right this, hs1, hs2]
  rw [hbad, Finset.mem_filter, hs3, hgz]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp [evalPQ, linPQ]

/-- Aligned images: `(v, 0, 0) ∈ diag(B, B, B)(G)` for every `B`. -/
theorem aligned_one_point {n : ℕ} (B : Vec n ≃ₗ[ZMod 2] Vec n) (v : Vec n) :
    ∃ g ∈ G n, (B g.1, B g.2.1, B g.2.2) = (v, 0, 0) :=
  ⟨(B.symm v, 0, 0), by simp [G], by simp⟩

/-- Over any field: a `K`-linear image of `{(X, Y, β X Y)}` meets the affine plane `{(1, s, t)}`. -/
theorem affine_plane_hits {K : Type*} [Field K] (β : K → K → K) (h1 : ∀ X, β X 0 = 0)
    (h2 : ∀ Y, β 0 Y = 0) (h3 : ∀ X, β X X = X) (φ : (K × K × K) ≃ₗ[K] (K × K × K)) :
    ∃ X Y : K, φ (X, Y, β X Y) ≠ 0 ∧ (φ (X, Y, β X Y)).1 = 1 := by
  -- one of `φ e₁`, `φ e₂`, `φ (1, 1, 1)` has a nonzero first coordinate
  have key : ∃ w : K × K × K, (w = (1, 0, 0) ∨ w = (0, 1, 0) ∨ w = (1, 1, 1)) ∧ (φ w).1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have a1 := hcon (1, 0, 0) (Or.inl rfl)
    have a2 := hcon (0, 1, 0) (Or.inr (Or.inl rfl))
    have a3 := hcon (1, 1, 1) (Or.inr (Or.inr rfl))
    have e3 : (φ (0, 0, 1)).1 = 0 := by
      have : ((0 : K), (0 : K), (1 : K)) = (1, 1, 1) - (1, 0, 0) - (0, 1, 0) := by
        ext <;> simp
      rw [this, map_sub, map_sub]
      simp [a1, a2, a3]
    obtain ⟨v, hv⟩ := φ.surjective (1, 0, 0)
    have hsplit : v = v.1 • ((1 : K), (0 : K), (0 : K)) + v.2.1 • ((0 : K), (1 : K), (0 : K)) +
        v.2.2 • ((0 : K), (0 : K), (1 : K)) := by
      ext <;> simp
    have : (φ v).1 = 0 := by
      rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul]
      simp [a1, a2, e3]
    rw [hv] at this
    exact one_ne_zero this
  obtain ⟨w, hw, hc⟩ := key
  set c := (φ w).1
  have hmem : ∃ X Y : K, ((X, Y, β X Y) : K × K × K) = c⁻¹ • w := by
    rcases hw with rfl | rfl | rfl
    · exact ⟨c⁻¹, 0, by simp [h1]⟩
    · exact ⟨0, c⁻¹, by simp [h2]⟩
    · exact ⟨c⁻¹, c⁻¹, by simp [h3]⟩
  obtain ⟨X, Y, hXY⟩ := hmem
  have hfirst : (φ (X, Y, β X Y)).1 = 1 := by
    rw [hXY, map_smul]
    simp only [Prod.smul_fst, smul_eq_mul]
    exact inv_mul_cancel₀ hc
  refine ⟨X, Y, fun h0 => ?_, hfirst⟩
  rw [h0] at hfirst
  exact zero_ne_one hfirst

theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/3e7ee2311bf0/sp323/lean/check_sp323_parabolic.lean · wm__gh_jkivilin_53475ae9_1

theorem vec_mul_self {n : ℕ} (f : Vec n) : f * f = f := funext fun i => zmod2_mul_self (f i)

/-- Class K3: `φ ∘ diag(B, B, B)` with `B` an `F₂`-basis of `K` and `φ` `K`-linear; every such image of
`G` meets the affine plane `{(1, s, t)}` (`|K|²` points) outside `0`. -/
theorem k3_affine_plane_hits {K : Type*} [Field K] [Module (ZMod 2) K] {n : ℕ}
    (B : Vec n ≃ₗ[ZMod 2] K) (φ : (K × K × K) ≃ₗ[K] (K × K × K)) :
    ∃ g ∈ G n, φ (B g.1, B g.2.1, B g.2.2) ≠ 0 ∧ (φ (B g.1, B g.2.1, B g.2.2)).1 = 1 := by
  obtain ⟨X, Y, hne, h1⟩ := affine_plane_hits (fun X Y => B (B.symm X * B.symm Y))
    (fun X => by rw [map_zero, mul_zero, map_zero]) (fun Y => by rw [map_zero, zero_mul, map_zero])
    (fun X => by rw [vec_mul_self, LinearEquiv.apply_symm_apply]) φ
  refine ⟨(B.symm X, B.symm Y, B.symm X * B.symm Y), rfl, ?_⟩
  simp only [LinearEquiv.apply_symm_apply]
  exact ⟨hne, h1⟩

theorem zmod2_eq_one_of_mul : ∀ {a b : ZMod 2}, a * b = 1 → a = 1 ∧ b = 1 := by
  decide

theorem vec_eq_one_of_mul {n : ℕ} {x y : Vec n} (h : x * y = 1) : x = 1 ∧ y = 1 :=
  ⟨funext fun i => (zmod2_eq_one_of_mul (congrFun h i)).1,
    funext fun i => (zmod2_eq_one_of_mul (congrFun h i)).2⟩

/-- The `K`-linear map used in `k3_affine_plane_tight`:
`(X, Y, Z) ↦ (γ⁻¹ Z, X - Z + s γ⁻¹ Z, Y - Z + t γ⁻¹ Z)`. -/
def tightMap {K : Type*} [Field K] (γ s t : K) (hγ : γ ≠ 0) : (K × K × K) ≃ₗ[K] (K × K × K) where
  toFun v := (γ⁻¹ * v.2.2, v.1 - v.2.2 + s * γ⁻¹ * v.2.2, v.2.1 - v.2.2 + t * γ⁻¹ * v.2.2)
  invFun w := (w.2.1 + γ * w.1 - s * w.1, w.2.2 + γ * w.1 - t * w.1, γ * w.1)
  map_add' a b := by
    ext <;> simp <;> ring
  map_smul' c a := by
    ext <;> simp <;> ring
  left_inv v := by
    ext <;> simp <;> field_simp <;> ring
  right_inv w := by
    ext <;> simp <;> field_simp <;> ring

/-- Tightness of the affine plane for class K3: for every point `(1, s, t)` some K3 image meets the
affine plane `{(1, *, *)}` in that point only.  So no proper subset of the plane hits every K3 image. -/
theorem k3_affine_plane_tight {K : Type*} [Field K] [Module (ZMod 2) K] {n : ℕ} (hn : 0 < n)
    (B : Vec n ≃ₗ[ZMod 2] K) (s t : K) :
    ∃ φ : (K × K × K) ≃ₗ[K] (K × K × K),
      (∃ g ∈ G n, φ (B g.1, B g.2.1, B g.2.2) = (1, s, t)) ∧
      ∀ g ∈ G n, (φ (B g.1, B g.2.1, B g.2.2)).1 = 1 → φ (B g.1, B g.2.1, B g.2.2) = (1, s, t) := by
  have h1 : (1 : Vec n) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    exact one_ne_zero this
  have hγ : B 1 ≠ 0 := fun h => h1 (B.injective (h.trans (map_zero B).symm))
  have hpt : tightMap (B 1) s t hγ (B 1, B 1, B 1) = (1, s, t) := by
    simp only [tightMap, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    ext <;> simp <;> field_simp
  refine ⟨tightMap (B 1) s t hγ, ⟨(1, 1, 1), by simp [G], by simpa using hpt⟩, ?_⟩
  intro g hg hfirst
  have hgz : g.2.2 = g.1 * g.2.1 := hg
  have hz : B g.2.2 = B 1 := by
    have : (B 1)⁻¹ * B g.2.2 = 1 := hfirst
    field_simp at this
    exact this
  have hxy := vec_eq_one_of_mul (hgz ▸ B.injective hz)
  rw [hgz, hxy.1, hxy.2, mul_one]
  exact hpt

end SP323

#print axioms SP323.card_coset
#print axioms SP323.coset_hits
#print axioms SP323.shear_lower
#print axioms SP323.aligned_one_point
#print axioms SP323.affine_plane_hits
#print axioms SP323.k3_affine_plane_hits
#print axioms SP323.k3_affine_plane_tight

-- End of nexp-cards/rungs/3e7ee2311bf0/sp323/lean/check_sp323_parabolic.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_53475ae9
