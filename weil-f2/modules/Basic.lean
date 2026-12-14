import Mathlib

/-!
# The character attached to a rational function with simple poles (characteristic 2)

`Q` is a monic polynomial over a field `F` of characteristic 2 and `N` a numerator. For `h` coprime to `Q`,
`lam Q N h` is the coefficient of `X ^ (deg Q - 1)` in the remainder of `N * h' * h⁻¹` modulo `Q`, where `h⁻¹`
is an inverse of `h` modulo `Q`. It is additive on products (`lam_mul`): the logarithmic derivative.
-/

namespace SP276

open Polynomial

variable {F : Type*} [Field F]

/-- The top-coefficient functional modulo `Q`. -/
noncomputable def EQ (Q p : F[X]) : F := (p %ₘ Q).coeff (Q.natDegree - 1)

theorem EQ_congr {Q p p' : F[X]} (hQ : Q.Monic) (h : Q ∣ p - p') : EQ Q p = EQ Q p' := by
  unfold EQ
  rw [Polynomial.modByMonic_eq_of_dvd_sub hQ h]

theorem EQ_add (Q p p' : F[X]) : EQ Q (p + p') = EQ Q p + EQ Q p' := by
  unfold EQ
  rw [Polynomial.add_modByMonic, coeff_add]

open Classical in
/-- An inverse of `h` modulo `Q` (zero if there is none). -/
noncomputable def invQ (Q h : F[X]) : F[X] :=
  if hc : IsCoprime h Q then Classical.choose hc else 0

theorem invQ_spec {Q h : F[X]} (hc : IsCoprime h Q) : Q ∣ invQ Q h * h - 1 := by
  unfold invQ
  rw [dif_pos hc]
  obtain ⟨b, hb⟩ := Classical.choose_spec hc
  exact ⟨-b, by linear_combination hb⟩

/-- The additive character exponent. -/
noncomputable def lam (Q N h : F[X]) : F := EQ Q (N * derivative h * invQ Q h)

/-- Any inverse may be used. -/
theorem lam_eq {Q N h g : F[X]} (hQ : Q.Monic) (hc : IsCoprime h Q) (hg : Q ∣ g * h - 1) :
    lam Q N h = EQ Q (N * derivative h * g) := by
  unfold lam
  apply EQ_congr hQ
  obtain ⟨u, hu⟩ := invQ_spec hc
  obtain ⟨v, hv⟩ := hg
  exact ⟨N * derivative h * (g * u - invQ Q h * v), by linear_combination N * derivative h * g * hu - N * derivative h * invQ Q h * hv⟩

/-- The logarithmic derivative is additive. -/
theorem lam_mul {Q N h₁ h₂ : F[X]} (hQ : Q.Monic) (h1 : IsCoprime h₁ Q) (h2 : IsCoprime h₂ Q) :
    lam Q N (h₁ * h₂) = lam Q N h₁ + lam Q N h₂ := by
  have h12 : IsCoprime (h₁ * h₂) Q := h1.mul_left h2
  obtain ⟨u1, hu1⟩ := invQ_spec h1
  obtain ⟨u2, hu2⟩ := invQ_spec h2
  have hg : Q ∣ (invQ Q h₁ * invQ Q h₂) * (h₁ * h₂) - 1 :=
    ⟨u1 * (invQ Q h₂ * h₂) + u2, by linear_combination (invQ Q h₂ * h₂) * hu1 + hu2⟩
  rw [lam_eq hQ h12 hg]
  unfold lam
  rw [← EQ_add]
  apply EQ_congr hQ
  refine ⟨N * derivative h₁ * invQ Q h₁ * u2 + N * derivative h₂ * invQ Q h₂ * u1, ?_⟩
  rw [derivative_mul]
  linear_combination N * derivative h₁ * invQ Q h₁ * hu2 + N * derivative h₂ * invQ Q h₂ * hu1

theorem lam_one (Q N : F[X]) : lam Q N 1 = 0 := by
  unfold lam EQ
  simp

end SP276

#print axioms SP276.lam_mul
