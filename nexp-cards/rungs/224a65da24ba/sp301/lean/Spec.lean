import SP301.Decide

/-!
# Hub task 224a65da24ba, part 8: the decision circuit computes the vote test
-/

namespace SP301

open SP282 SP300

variable {K : Type} [Field K] [CharP K 2] [Fintype K] [DecidableEq K] {m : ℕ}
  (φ : K ≃+ (Fin (m + 1) → ZMod 2)) (co : K ≃+ (Fin (m + 1) → ZMod 2))
  (hK : Fintype.card K = 2 ^ (m + 1)) (lam s : K) (i0 i1 : Fin (m + 1))

theorem spec (y : Fin m ⊕ Fin m → ZMod 2) :
    dec5 (FE φ co hK lam s i1 (FD2 (FD1 co (FC co (FB co (FA φ co i0 y)))))) = 1 ↔
      test (m + 1) lam (φ.symm (rep i0 (fun j => y (Sum.inl j)))) (φ.symm (rep i1 (fun j => y (Sum.inr j))) + s) := by
  obtain ⟨x, hx⟩ : ∃ x : K, x = φ.symm (rep i0 (fun j => y (Sum.inl j))) := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v : K, v = φ.symm (rep i1 (fun j => y (Sum.inr j))) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : K, p = x ^ 2 + x := ⟨_, rfl⟩
  rw [← hx, ← hv0]
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have e : FD2 (FD1 co (FC co (FB co (FA φ co i0 y)))) =
      Sum.elim (Sum.elim (co (p⁻¹ + x * p⁻¹)) (co (x * p⁻¹)))
        (Sum.elim (fun _ => ∏ i, (1 + co p i)) (fun j => y (Sum.inr j))) := by
    have eX : inT φ co i0 (fun j => y (Sum.inl j)) = co x := by rw [hx]; rfl
    have eP : pT K x = p := by rw [hp]; simp [pT, frobAdd]
    funext t
    rcases t with (i | i) | (u | j)
    · simp only [FD2, FD1, FC, FB, FA, Sum.elim_inl, Sum.elim_inr, eX, AddEquiv.symm_apply_apply, eP, map_add]
      rfl
    · simp only [FD2, FD1, FC, FB, FA, Sum.elim_inl, Sum.elim_inr, eX, AddEquiv.symm_apply_apply, eP]
    · simp only [FD2, FD1, FC, FB, FA, Sum.elim_inl, Sum.elim_inr, eX, AddEquiv.symm_apply_apply, eP]
    · simp only [FD2, FD1, FC, FB, FA, Sum.elim_inl, Sum.elim_inr]
  rw [e]
  have ea : ∀ w : K, trB φ co hK i1 (fun j => y (Sum.inr j)) (co w) + trT co hK s (co w) =
      tauF (m + 1) ((v0 + s) * w) := by
    intro w
    show tauF (m + 1) (φ.symm (rep i1 (fun j => y (Sum.inr j))) * co.symm (co w)) +
      tauF (m + 1) (s * co.symm (co w)) = _
    rw [AddEquiv.symm_apply_apply, ← tauF_add hK, ← add_mul, hv0]
  have el : ∀ w : K, trT co hK lam (co w) = tauF (m + 1) (lam * w) := by
    intro w
    show tauF (m + 1) (lam * co.symm (co w)) = _
    rw [AddEquiv.symm_apply_apply]
  have eFE : FE φ co hK lam s i1 (Sum.elim (Sum.elim (co (p⁻¹ + x * p⁻¹)) (co (x * p⁻¹)))
        (Sum.elim (fun _ => ∏ i, (1 + co p i)) (fun j => y (Sum.inr j)))) =
      ![tauF (m + 1) ((v0 + s) * (p⁻¹ + x * p⁻¹)), tauF (m + 1) ((v0 + s) * (x * p⁻¹)),
        tauF (m + 1) (lam * (p⁻¹ + x * p⁻¹)), tauF (m + 1) (lam * (x * p⁻¹)), ∏ i, (1 + co p i)] := by
    simp only [FE, Sum.elim_inl, Sum.elim_inr]
    rw [ea, ea, el, el]
  rw [eFE, dec5_spec]
  have hz : (∏ i, (1 + co p i)) = 0 ↔ (x ≠ 0 ∧ x ≠ 1) := by
    have h1 : (∏ i, (1 + co p i)) = 1 ↔ p = 0 := by
      rw [prod1_eq_one]
      constructor
      · intro h
        exact co.injective (by rw [map_zero]; funext i; exact h i)
      · intro h i
        rw [h, map_zero]; rfl
    have hp' : p = x * (x + 1) := by rw [hp]; ring
    have h2 : p = 0 ↔ ¬(x ≠ 0 ∧ x ≠ 1) := by
      rw [hp', mul_eq_zero, ← ne1_iff x]
      tauto
    rcases h01 (∏ i, (1 + co p i)) with h | h
    · have : ¬(∏ i, (1 + co p i)) = 1 := by rw [h]; decide
      rw [h1, h2] at this
      simp only [h, true_iff]
      tauto
    · have h' := h
      rw [h1, h2] at h'
      simp only [h, show ¬((1 : ZMod 2) = 0) by decide, false_iff]
      exact h'
  unfold test
  rw [votes_iff hK, hz]
  by_cases hx01 : x ≠ 0 ∧ x ≠ 1
  · obtain ⟨hx0, hx1⟩ := hx01
    have hx1' : x + 1 ≠ 0 := (ne1_iff x).mpr hx1
    have y1 : p⁻¹ + x * p⁻¹ = x⁻¹ := by
      rw [hp]; field_simp <;> ring
    have y2 : x * p⁻¹ = (x + 1)⁻¹ := by
      rw [hp]; field_simp <;> ring
    rw [y1, y2]
    simp only [← div_eq_mul_inv, tauF_eq_zero, tauF_eq_one hK]
    tauto
  · tauto

end SP301

#print axioms SP301.spec
