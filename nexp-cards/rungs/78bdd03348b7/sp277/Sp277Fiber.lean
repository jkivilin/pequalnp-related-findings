import Mathlib

/-
  nexp-cards/rungs/78bdd03348b7/sp277/Sp277Fiber.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_cef0d49b.
-/

/-!
# sp277: the counting step of the evaluation-only bound

For a finite vector space `V` over a finite field `K`, linearly independent `v : Fin k → V` and
arbitrary targets `g : Fin k → V`, the invertible linear maps `A` with `A (v i) = g i` for all `i`
number at most `|GL(V)| / ∏_{i<k} (q^n - q^i)`.  For a uniformly random `A` this is
`Pr[A v_i = g_i for all i] ≤ 1 / ∏_{i<k} (q^n - q^i)`.
-/

open Module

namespace Sp277

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Finite V]

omit [Fintype K] in
theorem exists_equiv_of_linearIndependent {k : ℕ} {v s : Fin k → V}
    (hv : LinearIndependent K v) (hs : LinearIndependent K s) :
    ∃ g : V ≃ₗ[K] V, ∀ i, g (v i) = s i := by
  have : FiniteDimensional K V := Module.Finite.of_finite
  let f := (Basis.span hv).equiv (Basis.span hs) (Equiv.refl _)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, fun i => ?_⟩
  have h1 := hg (Basis.span hv i)
  have h2 : f (Basis.span hv i) = Basis.span hs i := by
    simp only [f]
    exact Basis.equiv_apply _ i _ (Equiv.refl _)
  rw [h2] at h1
  have h3 : ((Basis.span hv i : Submodule.span K (Set.range v)) : V) = v i := by
    rw [Basis.span_apply]
  have h4 : ((Basis.span hs i : Submodule.span K (Set.range s)) : V) = s i := by
    rw [Basis.span_apply]
  rw [h3] at h1
  rw [← h1, h4]

theorem card_fiber_mul_le {k : ℕ} (v g : Fin k → V) (hv : LinearIndependent K v) :
    Nat.card {A : V ≃ₗ[K] V // ∀ i, A (v i) = g i} *
        ∏ i : Fin k, (Fintype.card K ^ finrank K V - Fintype.card K ^ i.val) ≤
      Nat.card (V ≃ₗ[K] V) := by
  have : FiniteDimensional K V := Module.Finite.of_finite
  have hk : k ≤ finrank K V := by
    simpa using hv.fintype_card_le_finrank
  rw [← card_linearIndependent (K := K) (V := V) hk, ← Nat.card_prod]
  have : Finite (V ≃ₗ[K] V) := Finite.of_injective (fun e => (e : V → V)) DFunLike.coe_injective
  rcases isEmpty_or_nonempty {A : V ≃ₗ[K] V // ∀ i, A (v i) = g i} with h | ⟨⟨A0, hA0⟩⟩
  · simp
  · choose B hB using fun s : {s : Fin k → V // LinearIndependent K s} =>
      exists_equiv_of_linearIndependent hv s.2
    refine Nat.card_le_card_of_injective
      (fun p : {A : V ≃ₗ[K] V // ∀ i, A (v i) = g i} × {s : Fin k → V // LinearIndependent K s} =>
        (p.1.1.trans A0.symm).trans (B p.2)) ?_
    rintro ⟨⟨A, hA⟩, s⟩ ⟨⟨A', hA'⟩, s'⟩ h
    simp only at h
    have key : ∀ (A : V ≃ₗ[K] V) (hA : ∀ i, A (v i) = g i)
        (s : {s : Fin k → V // LinearIndependent K s}) (i : Fin k),
        ((A.trans A0.symm).trans (B s)) (v i) = s.1 i := by
      intro A hA s i
      simp only [LinearEquiv.trans_apply, hA i]
      rw [← hA0 i, LinearEquiv.symm_apply_apply, hB s i]
    have hs : s = s' := by
      apply Subtype.ext
      funext i
      rw [← key A hA s i, ← key A' hA' s' i, h]
    subst hs
    have hAA : A = A' := by
      ext x
      have := congrArg (fun e : V ≃ₗ[K] V => A0 ((B s).symm (e x))) h
      simpa using this
    subst hAA
    rfl

end Sp277

#print axioms Sp277.card_fiber_mul_le

-- End of nexp-cards/rungs/78bdd03348b7/sp277/Sp277Fiber.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_cef0d49b
