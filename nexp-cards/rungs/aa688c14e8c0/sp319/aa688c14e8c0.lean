import Mathlib

/-
  aa688c14e8c0/sp319/aa688c14e8c0.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_ea67ccf1.
-/

/-!
# Two deterministic lemmas (card aa688c14e8c0)

`route`: if every point lies in at most `d` of the sets `D i`, then `d * m` fixed functions send every hitting
set of the family onto the whole array `A`. `quarter`: a nonzero combination of the bits `x_i`, `y_i`, `x_i y_i`
takes each value on at least a quarter of all pairs `(x, y)`.
-/

namespace SP319

open Finset

theorem route (V : Type) [Fintype V] [DecidableEq V] (r d m : ℕ) (D : Fin r → Finset V) (A : Fin r → Fin m → V)
    (hd : ∀ x : V, (Finset.univ.filter (fun i ↦ x ∈ D i)).card ≤ d) :
    ∃ F : Fin d → Fin m → V → V, ∀ H : Finset V, (∀ i, ∃ x ∈ H, x ∈ D i) →
      ∀ i j, ∃ k, ∃ x ∈ H, F k j x = A i j := by
  classical
  let s : V → Finset (Fin r) := fun x => Finset.univ.filter (fun i ↦ x ∈ D i)
  let F : Fin d → Fin m → V → V := fun k j x =>
    if h : k.val < (s x).card then A (((s x).equivFin.symm ⟨k.val, h⟩).1) j else x
  refine ⟨F, fun H hH i j => ?_⟩
  obtain ⟨x, hxH, hxD⟩ := hH i
  have hi : i ∈ s x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩
  let k' : Fin (s x).card := (s x).equivFin ⟨i, hi⟩
  refine ⟨⟨k'.val, lt_of_lt_of_le k'.isLt (hd x)⟩, x, hxH, ?_⟩
  show (if h : k'.val < (s x).card then A (((s x).equivFin.symm ⟨k'.val, h⟩).1) j else x) = A i j
  rw [dif_pos k'.isLt]
  have : (s x).equivFin.symm ⟨k'.val, k'.isLt⟩ = ⟨i, hi⟩ := by
    show (s x).equivFin.symm k' = ⟨i, hi⟩
    exact Equiv.symm_apply_apply _ _
  rw [this]

theorem bit_solve : ∀ α β γ s t : ZMod 2, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) →
    ∃ u v : ZMod 2, (α * u + β * v + γ * u * v) + s = t := by decide

theorem quarter (n : ℕ) (a b c : Fin n → ZMod 2) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (t : ZMod 2) :
    4 ^ n ≤ 4 * (Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
      Finset.univ.sum (fun i : Fin n ↦ a i * p.1 i + b i * p.2 i + c i * p.1 i * p.2 i) = t)).card := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i0, a i0 ≠ 0 ∨ b i0 ≠ 0 ∨ c i0 ≠ 0 := by
    rcases h with h | h | h
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h; exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h; exact ⟨i, Or.inr (Or.inl hi)⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h; exact ⟨i, Or.inr (Or.inr hi)⟩
  let term : (Fin n → ZMod 2) × (Fin n → ZMod 2) → Fin n → ZMod 2 :=
    fun p i => a i * p.1 i + b i * p.2 i + c i * p.1 i * p.2 i
  let rest : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ZMod 2 :=
    fun p => ∑ i ∈ Finset.univ.erase i0, term p i
  have hsplit : ∀ p, ∑ i, term p i = term p i0 + rest p := fun p =>
    (Finset.add_sum_erase Finset.univ (term p) (Finset.mem_univ i0)).symm
  choose u v huv using fun p => bit_solve (a i0) (b i0) (c i0) (rest p) t hi0
  let Φ : (Fin n → ZMod 2) × (Fin n → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
    fun p => (Function.update p.1 i0 (u p), Function.update p.2 i0 (v p))
  have hrest : ∀ p, rest (Φ p) = rest p := by
    intro p
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
    show a i * Function.update p.1 i0 (u p) i + b i * Function.update p.2 i0 (v p) i +
      c i * Function.update p.1 i0 (u p) i * Function.update p.2 i0 (v p) i = _
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  have hΦ : ∀ p ∈ (Finset.univ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))),
      Φ p ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
        Finset.univ.sum (fun i : Fin n ↦ a i * p.1 i + b i * p.2 i + c i * p.1 i * p.2 i) = t) := by
    intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show ∑ i, term (Φ p) i = t
    rw [hsplit, hrest]
    show a i0 * Function.update p.1 i0 (u p) i0 + b i0 * Function.update p.2 i0 (v p) i0 +
      c i0 * Function.update p.1 i0 (u p) i0 * Function.update p.2 i0 (v p) i0 + rest p = t
    rw [Function.update_self, Function.update_self]
    exact huv p
  have hfib : ∀ q ∈ Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
        Finset.univ.sum (fun i : Fin n ↦ a i * p.1 i + b i * p.2 i + c i * p.1 i * p.2 i) = t),
      ((Finset.univ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))).filter fun p => Φ p = q).card ≤ 4 := by
    intro q _
    have h4 : (Finset.univ : Finset (ZMod 2 × ZMod 2)).card = 4 := by decide
    rw [← h4]
    refine Finset.card_le_card_of_injOn (fun p => (p.1 i0, p.2 i0)) (fun _ _ => Finset.mem_univ _) ?_
    intro p hp p' hp' hpp
    have e1 : Φ p = q := (Finset.mem_filter.mp hp).2
    have e2 : Φ p' = q := (Finset.mem_filter.mp hp').2
    have e : Φ p = Φ p' := e1.trans e2.symm
    have h1 : p.1 i0 = p'.1 i0 := congrArg Prod.fst hpp
    have h2 : p.2 i0 = p'.2 i0 := congrArg Prod.snd hpp
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · by_cases hi : i = i0
      · rw [hi]; exact h1
      · have := congrFun (congrArg Prod.fst e) i
        simpa [Φ, Function.update_of_ne hi] using this
    · by_cases hi : i = i0
      · rw [hi]; exact h2
      · have := congrFun (congrArg Prod.snd e) i
        simpa [Φ, Function.update_of_ne hi] using this
  have hcard := Finset.card_le_mul_card_image_of_maps_to hΦ 4 hfib
  have huniv : (Finset.univ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))).card = 4 ^ n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_two,
      ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [← huniv]
  exact hcard

end SP319

open SP319 in
theorem X : (∀ (V : Type) [Fintype V] [DecidableEq V] (r d m : ℕ) (D : Fin r → Finset V) (A : Fin r → Fin m → V), (∀ x : V, (Finset.univ.filter (fun i ↦ x ∈ D i)).card ≤ d) → ∃ F : Fin d → Fin m → V → V, ∀ H : Finset V, (∀ i, ∃ x ∈ H, x ∈ D i) → ∀ i j, ∃ k, ∃ x ∈ H, F k j x = A i j) ∧
(∀ (n : ℕ) (a b c : Fin n → ZMod 2), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) → ∀ t : ZMod 2, 4 ^ n ≤ 4 * (Finset.univ.filter (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ Finset.univ.sum (fun i : Fin n ↦ a i * p.1 i + b i * p.2 i + c i * p.1 i * p.2 i) = t)).card) :=
  ⟨fun V _ _ r d m D A hd => route V r d m D A hd, fun n a b c h t => quarter n a b c h t⟩

-- End of aa688c14e8c0/sp319/aa688c14e8c0.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_ea67ccf1
