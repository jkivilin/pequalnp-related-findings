import Mathlib

/-
  nexp-cards/rungs/3e7ee2311bf0/sp323/lean/check_sp323_quadric.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_04bc2853.
-/

/-!
# sp323: cosets of the `z`-axis meet every image fixing it outside every quadric

`V = F₂ⁿ × F₂ⁿ × F₂ⁿ`, `G = {(x, y, x ∧ y)}` (pointwise product), `E = {(0, 0, z)}`.
`LowDeg coord d f`: `f` is a sum of monomials of degree at most `d` in the coordinate functions `coord`.

`quadric_hits`: let `D` be linear and invertible with `D(E) = E`, and let `q` be a polynomial of degree at
most `2` on `V` with `q 0 = 0` that is nonzero somewhere on `D(G)`.  Then some `g ∈ G` has `q (D g) ≠ 0`
and the first two blocks of `D g` equal the indicator vector of a set `T` with `1 ≤ |T| ≤ 4`.
So the `∑_{i=1}^{4} C(2n, i)` cosets `u + E` with `1 ≤ wt u ≤ 4` (affine `n`-spaces) meet every such
image outside every such quadric.
-/

namespace SP323Q

abbrev Vec (n : ℕ) := Fin n → ZMod 2
abbrev V (n : ℕ) := Vec n × Vec n × Vec n

def G (n : ℕ) : Set (V n) := {v | v.2.2 = v.1 * v.2.1}

def E (n : ℕ) : Set (V n) := {v | v.1 = 0 ∧ v.2.1 = 0}

/-! ## Low-degree functions -/

section LowDeg

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f` is a polynomial of degree at most `d` in the coordinates `coord i`. -/
def LowDeg (coord : ι → α → ZMod 2) (d : ℕ) (f : α → ZMod 2) : Prop :=
  ∃ c : Finset ι → ZMod 2, (∀ S, c S ≠ 0 → S.card ≤ d) ∧
    ∀ a, f a = ∑ S : Finset ι, c S * ∏ i ∈ S, coord i a

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem prod_eq_ite (S : Finset ι) (x : ι → ZMod 2) :
    ∏ i ∈ S, x i = if ∀ i ∈ S, x i = 1 then 1 else 0 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih]
    rcases zmod2_cases (x a) with h | h
    · simp [h]
    · simp [h]

theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

omit [Fintype ι] in
theorem prod_union_zmod2 (S T : Finset ι) (x : ι → ZMod 2) :
    (∏ i ∈ S, x i) * ∏ i ∈ T, x i = ∏ i ∈ S ∪ T, x i := by
  have hsub : S ∩ T ⊆ S ∪ T := fun i hi => Finset.mem_union_left _ (Finset.mem_of_mem_inter_left hi)
  rw [← Finset.prod_union_inter, ← Finset.prod_sdiff hsub, mul_assoc, zmod2_mul_self]

variable {coord : ι → α → ZMod 2}

omit [DecidableEq ι] in
theorem LowDeg.mono {d e : ℕ} {f : α → ZMod 2} (h : LowDeg coord d f) (hde : d ≤ e) :
    LowDeg coord e f := by
  obtain ⟨c, hc, hf⟩ := h
  exact ⟨c, fun S hS => (hc S hS).trans hde, hf⟩

theorem LowDeg.const (d : ℕ) (b : ZMod 2) : LowDeg coord d (fun _ => b) := by
  refine ⟨fun S => if S = ∅ then b else 0, fun S hS => ?_, fun a => ?_⟩
  · by_cases h : S = ∅
    · simp [h]
    · exact absurd (ite_eq_right h) hS
  · simp [Finset.sum_ite_eq']

theorem LowDeg.coord_fun (i : ι) {d : ℕ} (hd : 1 ≤ d) : LowDeg coord d (coord i) := by
  refine ⟨fun S => if S = {i} then 1 else 0, fun S hS => ?_, fun a => ?_⟩
  · by_cases h : S = {i}
    · simp [h, hd]
    · exact absurd (ite_eq_right h) hS
  · simp [Finset.sum_ite_eq']

omit [DecidableEq ι] in
theorem LowDeg.add {d : ℕ} {f g : α → ZMod 2} (hf : LowDeg coord d f) (hg : LowDeg coord d g) :
    LowDeg coord d (fun a => f a + g a) := by
  obtain ⟨c, hc, hfc⟩ := hf
  obtain ⟨c', hc', hgc⟩ := hg
  refine ⟨fun S => c S + c' S, fun S hS => ?_, fun a => ?_⟩
  · have hS' : c S + c' S ≠ 0 := hS
    by_cases h : c S = 0
    · rw [h, zero_add] at hS'; exact hc' S hS'
    · exact hc S h
  · show f a + g a = ∑ S, (c S + c' S) * ∏ i ∈ S, coord i a
    rw [hfc, hgc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring

omit [DecidableEq ι] in
theorem LowDeg.const_mul {d : ℕ} (b : ZMod 2) {f : α → ZMod 2} (hf : LowDeg coord d f) :
    LowDeg coord d (fun a => b * f a) := by
  obtain ⟨c, hc, hfc⟩ := hf
  refine ⟨fun S => b * c S, fun S hS => hc S fun h => hS (by show b * c S = 0; rw [h, mul_zero]),
    fun a => ?_⟩
  show b * f a = ∑ S, b * c S * ∏ i ∈ S, coord i a
  rw [hfc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

theorem LowDeg.mul {d e : ℕ} {f g : α → ZMod 2} (hf : LowDeg coord d f) (hg : LowDeg coord e g) :
    LowDeg coord (d + e) (fun a => f a * g a) := by
  obtain ⟨c, hc, hfc⟩ := hf
  obtain ⟨c', hc', hgc⟩ := hg
  let P := (Finset.univ : Finset (Finset ι × Finset ι))
  refine ⟨fun U => ∑ p ∈ P with p.1 ∪ p.2 = U, c p.1 * c' p.2, fun U hU => ?_, fun a => ?_⟩
  · obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := P.filter fun p => p.1 ∪ p.2 = U) hU
    rw [Finset.mem_filter] at hp
    have h1 : c p.1 ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have h2 : c' p.2 ≠ 0 := fun h => hne (by rw [h, mul_zero])
    rw [← hp.2]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hc _ h1) (hc' _ h2))
  · show f a * g a = ∑ U, (∑ p ∈ P with p.1 ∪ p.2 = U, c p.1 * c' p.2) * ∏ i ∈ U, coord i a
    rw [hfc, hgc, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.sum_fiberwise (s := Finset.univ ×ˢ Finset.univ) (g := fun p => p.1 ∪ p.2)]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [← hp.2, ← prod_union_zmod2]
    ring

theorem LowDeg.prod {τ : Type*} [DecidableEq τ] {d : ℕ} (S : Finset τ) {F : τ → α → ZMod 2}
    (hF : ∀ i ∈ S, LowDeg coord d (F i)) : LowDeg coord (S.card * d) (fun a => ∏ i ∈ S, F i a) := by
  induction S using Finset.induction with
  | empty => simpa using LowDeg.const (coord := coord) 0 1
  | insert j S hj ih =>
    have h1 := hF j (Finset.mem_insert_self j S)
    have h2 := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have h3 := LowDeg.mul h1 h2
    simp only [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    exact h3.mono (by ring_nf; omega)

theorem LowDeg.sum {τ : Type*} [DecidableEq τ] {d : ℕ} (S : Finset τ) {F : τ → α → ZMod 2}
    (hF : ∀ i ∈ S, LowDeg coord d (F i)) : LowDeg coord d (fun a => ∑ i ∈ S, F i a) := by
  induction S using Finset.induction with
  | empty => simpa using LowDeg.const (coord := coord) d 0
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact LowDeg.add (hF j (Finset.mem_insert_self j S))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- Composition: degree `≤ d` in coordinates that are themselves of degree `≤ e`. -/
theorem LowDeg.comp {β κ : Type*} [Fintype κ] [DecidableEq κ] {coordB : κ → β → ZMod 2}
    {d e : ℕ} {f : α → ZMod 2} (hf : LowDeg coord d f) (s : β → α)
    (hs : ∀ i, LowDeg coordB e (fun b => coord i (s b))) : LowDeg coordB (d * e) (fun b => f (s b)) := by
  obtain ⟨c, hc, hfc⟩ := hf
  have : (fun b => f (s b)) = fun b => ∑ S : Finset ι, c S * ∏ i ∈ S, coord i (s b) := by
    funext b; exact hfc (s b)
  rw [this]
  refine LowDeg.sum (Finset.univ : Finset (Finset ι)) fun S _ => ?_
  by_cases h0 : c S = 0
  · have : (fun b => c S * ∏ i ∈ S, coord i (s b)) = fun _ => (0 : ZMod 2) := by
      funext b; rw [h0, zero_mul]
    rw [this]; exact LowDeg.const _ 0
  · exact (LowDeg.const_mul (c S) (LowDeg.prod S fun i _ => hs i)).mono
      (Nat.mul_le_mul_right e (hc S h0))

end LowDeg

/-! ## Coordinates and the Hamming-ball lemma -/

/-- Coordinates of `V n`. -/
def coordV (n : ℕ) : Fin n ⊕ Fin n ⊕ Fin n → V n → ZMod 2
  | Sum.inl i => fun v => v.1 i
  | Sum.inr (Sum.inl i) => fun v => v.2.1 i
  | Sum.inr (Sum.inr i) => fun v => v.2.2 i

/-- Coordinates of `F₂ⁿ × F₂ⁿ`. -/
def coordU (n : ℕ) : Fin n ⊕ Fin n → Vec n × Vec n → ZMod 2
  | Sum.inl i => fun u => u.1 i
  | Sum.inr i => fun u => u.2 i

/-- The indicator vector of `T ⊆ Fin n ⊕ Fin n`. -/
def ind {n : ℕ} (T : Finset (Fin n ⊕ Fin n)) : Vec n × Vec n :=
  (fun i => if Sum.inl i ∈ T then 1 else 0, fun i => if Sum.inr i ∈ T then 1 else 0)

theorem coordU_ind {n : ℕ} (T : Finset (Fin n ⊕ Fin n)) (j : Fin n ⊕ Fin n) :
    coordU n j (ind T) = if j ∈ T then 1 else 0 := by
  cases j <;> rfl

theorem prod_ind {n : ℕ} (S T : Finset (Fin n ⊕ Fin n)) :
    ∏ j ∈ S, coordU n j (ind T) = if S ⊆ T then 1 else 0 := by
  rw [prod_eq_ite (x := fun j => coordU n j (ind T))]
  simp only [coordU_ind]
  by_cases h : S ⊆ T
  · rw [ite_eq_left h, ite_eq_left]
    intro j hj; rw [ite_eq_left (h hj)]
  · rw [ite_eq_right h, ite_eq_right]
    intro hall; apply h; intro j hj
    have := hall j hj
    by_contra hjT; rw [ite_eq_right hjT] at this; exact zero_ne_one this

/-- A nonzero function of degree `≤ d` is nonzero at a point of Hamming weight `≤ d`. -/
theorem LowDeg.exists_small {n d : ℕ} {f : Vec n × Vec n → ZMod 2} (hf : LowDeg (coordU n) d f)
    (hne : ∃ u, f u ≠ 0) : ∃ T : Finset (Fin n ⊕ Fin n), T.card ≤ d ∧ f (ind T) ≠ 0 := by
  classical
  obtain ⟨c, hc, hfc⟩ := hf
  have hsupp : (Finset.univ.filter fun S => c S ≠ 0).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    obtain ⟨u, hu⟩ := hne
    apply hu
    rw [hfc]
    refine Finset.sum_eq_zero fun S _ => ?_
    have : c S = 0 := by
      have := hcon (Finset.mem_univ S); push Not at this; exact this
    rw [this, zero_mul]
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image _ Finset.card hsupp
  rw [Finset.mem_filter] at hT
  refine ⟨T, hc T hT.2, ?_⟩
  rw [hfc]
  simp only [prod_ind]
  rw [Finset.sum_eq_single T]
  · simp [hT.2]
  · intro S _ hST
    by_cases hsub : S ⊆ T
    · have hlt : S.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hST⟩)
      have : c S = 0 := by
        by_contra h
        have := hmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      rw [this, zero_mul]
    · rw [ite_eq_right hsub, mul_zero]
  · intro h; exact absurd (Finset.mem_univ T) h

/-! ## Linear functions have degree one -/

/-- Unit vectors of `F₂ⁿ × F₂ⁿ` in the form produced by `LinearMap.pi_apply_eq_sum_univ`. -/
def bU (n : ℕ) : Fin n ⊕ Fin n → Vec n × Vec n
  | Sum.inl i => (fun j => if i = j then 1 else 0, 0)
  | Sum.inr i => (0, fun j => if i = j then 1 else 0)

/-- Unit vectors of `V n`. -/
def bV (n : ℕ) : Fin n ⊕ Fin n ⊕ Fin n → V n
  | Sum.inl i => (fun j => if i = j then 1 else 0, 0, 0)
  | Sum.inr (Sum.inl i) => (0, fun j => if i = j then 1 else 0, 0)
  | Sum.inr (Sum.inr i) => (0, 0, fun j => if i = j then 1 else 0)

theorem linU_expand {n : ℕ} (l : Vec n × Vec n →ₗ[ZMod 2] ZMod 2) (u : Vec n × Vec n) :
    l u = ∑ j, coordU n j u * l (bU n j) := by
  have h1 : u = (u.1, 0) + (0, u.2) := by
    rw [Prod.mk_add_mk, add_zero, zero_add]
  have hx := LinearMap.pi_apply_eq_sum_univ (l.comp (LinearMap.inl (ZMod 2) (Vec n) (Vec n))) u.1
  have hy := LinearMap.pi_apply_eq_sum_univ (l.comp (LinearMap.inr (ZMod 2) (Vec n) (Vec n))) u.2
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/3e7ee2311bf0/sp323/lean/check_sp323_quadric.lean · wm__gh_jkivilin_04bc2853_1
  simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, smul_eq_mul] at hx hy
  conv_lhs => rw [h1, map_add, hx, hy]
  rw [Fintype.sum_sum_type]
  rfl

theorem linV_expand {n : ℕ} (l : V n →ₗ[ZMod 2] ZMod 2) (v : V n) :
    l v = ∑ j, coordV n j v * l (bV n j) := by
  have h1 : v = (v.1, 0, 0) + (0, v.2.1, 0) + (0, 0, v.2.2) := by
    rw [Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk]
    simp
  have hx := LinearMap.pi_apply_eq_sum_univ
    (l.comp (LinearMap.inl (ZMod 2) (Vec n) (Vec n × Vec n))) v.1
  have hy := LinearMap.pi_apply_eq_sum_univ
    (l.comp ((LinearMap.inr (ZMod 2) (Vec n) (Vec n × Vec n)).comp
      (LinearMap.inl (ZMod 2) (Vec n) (Vec n)))) v.2.1
  have hz := LinearMap.pi_apply_eq_sum_univ
    (l.comp ((LinearMap.inr (ZMod 2) (Vec n) (Vec n × Vec n)).comp
      (LinearMap.inr (ZMod 2) (Vec n) (Vec n)))) v.2.2
  simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, smul_eq_mul] at hx hy hz
  have hx' : l (v.1, 0, 0) = ∑ i, v.1 i * l (fun j => if i = j then 1 else 0, 0, 0) := hx
  conv_lhs => rw [h1, map_add, map_add, hx', hy, hz]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

theorem lowDeg_of_expand {β κ : Type*} [Fintype κ] [DecidableEq κ] {coord : κ → β → ZMod 2}
    (f : β → ZMod 2) (b : κ → ZMod 2) (hf : ∀ x, f x = ∑ j, coord j x * b j) {d : ℕ} (hd : 1 ≤ d) :
    LowDeg coord d f := by
  have : f = fun x => ∑ j, b j * coord j x := by
    funext x; rw [hf]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this]
  exact LowDeg.sum Finset.univ fun j _ => LowDeg.const_mul (b j) (LowDeg.coord_fun j hd)

/-! ## The main statement -/

/-- The point of `G` over the coset `u + E` (pulled back by `D`). -/
def gpt {n : ℕ} (D : V n ≃ₗ[ZMod 2] V n) (u : Vec n × Vec n) : V n :=
  ((D.symm (u.1, u.2, 0)).1, (D.symm (u.1, u.2, 0)).2.1,
    (D.symm (u.1, u.2, 0)).1 * (D.symm (u.1, u.2, 0)).2.1)

/-- The coordinate functionals of `V n` are linear. -/
def coordLin {n : ℕ} : Fin n ⊕ Fin n ⊕ Fin n → (V n →ₗ[ZMod 2] ZMod 2)
  | Sum.inl i => (LinearMap.proj i).comp (LinearMap.fst _ _ _)
  | Sum.inr (Sum.inl i) => (LinearMap.proj i).comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  | Sum.inr (Sum.inr i) => (LinearMap.proj i).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

theorem coordLin_apply {n : ℕ} (j : Fin n ⊕ Fin n ⊕ Fin n) (v : V n) : coordLin j v = coordV n j v := by
  rcases j with i | i | i <;> rfl

/-- The embedding `u ↦ (u, 0)`. -/
def emb (n : ℕ) : Vec n × Vec n →ₗ[ZMod 2] V n :=
  LinearMap.prod (LinearMap.fst _ _ _) (LinearMap.prod (LinearMap.snd _ _ _) 0)

theorem gpt_coord_lowDeg {n : ℕ} (D : V n ≃ₗ[ZMod 2] V n) (j : Fin n ⊕ Fin n ⊕ Fin n) :
    LowDeg (coordU n) 2 (fun u => coordV n j (D (gpt D u))) := by
  -- the coordinates of `w = D⁻¹ (u, 0)` are linear in `u`
  have hw : ∀ k : Fin n ⊕ Fin n ⊕ Fin n,
      LowDeg (coordU n) 1 (fun u => coordV n k (D.symm (u.1, u.2, 0))) := by
    intro k
    let m : Vec n × Vec n →ₗ[ZMod 2] ZMod 2 :=
      (coordLin k).comp ((D.symm : V n →ₗ[ZMod 2] V n).comp (emb n))
    refine lowDeg_of_expand _ (fun i => m (bU n i)) (fun u => ?_) (le_refl 1)
    rw [← linU_expand m u, ← coordLin_apply]
    rfl
  -- the coordinates of `gpt D u` have degree at most 2
  have hg : ∀ k : Fin n ⊕ Fin n ⊕ Fin n, LowDeg (coordU n) 2 (fun u => coordV n k (gpt D u)) := by
    intro k
    rcases k with i | i | i
    · exact (hw (Sum.inl i)).mono (by norm_num)
    · exact (hw (Sum.inr (Sum.inl i))).mono (by norm_num)
    · exact LowDeg.mul (hw (Sum.inl i)) (hw (Sum.inr (Sum.inl i)))
  -- `D` followed by a coordinate is linear on `V n`
  let l := (coordLin j).comp (D : V n →ₗ[ZMod 2] V n)
  have hlin : LowDeg (coordV n) 1 l :=
    lowDeg_of_expand _ (fun i => l (bV n i)) (linV_expand l) (le_refl 1)
  have := LowDeg.comp hlin (gpt D) hg
  have heq : (fun u => coordV n j (D (gpt D u))) = fun u => l (gpt D u) := by
    funext u; rw [← coordLin_apply]; rfl
  rw [heq]
  simpa using this

theorem quadric_hits {n : ℕ} (D : V n ≃ₗ[ZMod 2] V n) (hE : ∀ v, D v ∈ E n ↔ v ∈ E n)
    (q : V n → ZMod 2) (hq : LowDeg (coordV n) 2 q) (hq0 : q 0 = 0)
    (hne : ∃ g ∈ G n, q (D g) ≠ 0) :
    ∃ T : Finset (Fin n ⊕ Fin n), 0 < T.card ∧ T.card ≤ 4 ∧
      ∃ g ∈ G n, ((D g).1, (D g).2.1) = ind T ∧ q (D g) ≠ 0 := by
  -- first blocks of `D (gpt D u)` are `u`
  have hfirst : ∀ u : Vec n × Vec n, ((D (gpt D u)).1, (D (gpt D u)).2.1) = u := by
    intro u
    have hdiff : gpt D u - D.symm (u.1, u.2, 0) ∈ E n := by
      refine ⟨?_, ?_⟩ <;> simp [gpt]
    have h2 := (hE _).mpr hdiff
    rw [map_sub, LinearEquiv.apply_symm_apply] at h2
    obtain ⟨h21, h22⟩ := h2
    have e1 : (D (gpt D u)).1 = u.1 := sub_eq_zero.mp h21
    have e2 : (D (gpt D u)).2.1 = u.2 := sub_eq_zero.mp h22
    rw [e1, e2]
  have hgptG : ∀ u, gpt D u ∈ G n := fun u => rfl
  -- every point of `D(G)` is `D (gpt D u)` for its own first blocks `u`
  have huniq : ∀ g ∈ G n, D g = D (gpt D ((D g).1, (D g).2.1)) := by
    intro g hg
    have hfu := hfirst ((D g).1, (D g).2.1)
    have h1 : (D (gpt D ((D g).1, (D g).2.1))).1 = (D g).1 := (Prod.ext_iff.mp hfu).1
    have h2 : (D (gpt D ((D g).1, (D g).2.1))).2.1 = (D g).2.1 := (Prod.ext_iff.mp hfu).2
    have hd : D (g - gpt D ((D g).1, (D g).2.1)) ∈ E n := by
      rw [map_sub]
      refine ⟨?_, ?_⟩
      · rw [Prod.fst_sub, h1, sub_self]
      · rw [Prod.snd_sub, Prod.fst_sub, h2, sub_self]
    rw [hE] at hd
    obtain ⟨d1, d2⟩ := hd
    rw [Prod.fst_sub] at d1
    rw [Prod.snd_sub, Prod.fst_sub] at d2
    have e1 := sub_eq_zero.mp d1
    have e2 := sub_eq_zero.mp d2
    have hgz : g.2.2 = g.1 * g.2.1 := hg
    have hgz' : (gpt D ((D g).1, (D g).2.1)).2.2 =
        (gpt D ((D g).1, (D g).2.1)).1 * (gpt D ((D g).1, (D g).2.1)).2.1 := rfl
    have : g = gpt D ((D g).1, (D g).2.1) := by
      refine Prod.ext e1 (Prod.ext e2 ?_)
      rw [hgz, hgz', e1, e2]
    rw [← this]
  -- the function `u ↦ q (D (gpt D u))` has degree at most 4
  have hf : LowDeg (coordU n) (2 * 2) (fun u => q (D (gpt D u))) :=
    LowDeg.comp hq (fun u => D (gpt D u)) (gpt_coord_lowDeg D)
  obtain ⟨g0, hg0, hq0'⟩ := hne
  have hne' : ∃ u, q (D (gpt D u)) ≠ 0 := ⟨_, by rw [← huniq g0 hg0]; exact hq0'⟩
  obtain ⟨T, hT, hTq⟩ := LowDeg.exists_small hf hne'
  have hT0 : 0 < T.card := by
    rw [Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hTq
    have hind : ind (∅ : Finset (Fin n ⊕ Fin n)) = 0 := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [ind]
    have hz : ((0 : Vec n × Vec n).1, (0 : Vec n × Vec n).2, (0 : Vec n)) = (0 : V n) := rfl
    have hg0 : gpt D 0 = 0 := by
      simp only [gpt, hz, map_zero]
      rfl
    rw [h, hind, hg0, map_zero, hq0]
  exact ⟨T, hT0, hT, gpt D (ind T), hgptG _, hfirst _, hTq⟩

end SP323Q

#print axioms SP323Q.LowDeg.exists_small
#print axioms SP323Q.LowDeg.comp
#print axioms SP323Q.LowDeg.mul
#print axioms SP323Q.gpt_coord_lowDeg
#print axioms SP323Q.quadric_hits

-- End of nexp-cards/rungs/3e7ee2311bf0/sp323/lean/check_sp323_quadric.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_04bc2853
