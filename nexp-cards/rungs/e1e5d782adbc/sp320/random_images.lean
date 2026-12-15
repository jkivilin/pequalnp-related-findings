import Mathlib

/-
  e1e5d782adbc/sp320/random_images.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_36383b91.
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

/-!
# Random images: the first moment (result R1 of 320)

`V` is a finite vector space over `F_2`, `T : V → V` any map, `g ≠ g'` nonzero. At most `|GL(V)| / (|V| - 2)`
invertible linear maps `D` satisfy `D g' = T (D g)` (`pair_count`). Summing over a family of maps `T i` and
over pairs from a set `G0` gives `triple_count`: the number of `(D, i, g, g')` with `g ≠ g'` in `G0` and
`D g' = T i (D g)`, times `|V| - 2`, is at most `|ι| * |G0|^2 * |GL(V)|`.
With `V = K^3`, `T a = multiplication by a` and `G0` the nonzero points of the product graph this is: for a
uniformly random image `S` the expected number of pairs of different nonzero points of `S` on a common `K`-line
is at most `2^n 16^n / (8^n - 2)`, about `4^n`.
-/

open Module

namespace SP320

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

theorem add_self_eq_zero' (v : V) : v + v = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_smul (ZMod 2) v, h2, zero_smul]

theorem indep2 (g g' : V) (h0 : g ≠ 0) (h0' : g' ≠ 0) (hne : g ≠ g') :
    LinearIndependent (ZMod 2) ![g, g'] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hbit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hs := hbit s
  have ht := hbit t
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · rw [zero_smul, one_smul, zero_add] at h; exact absurd h h0'
  · rw [zero_smul, one_smul, add_zero] at h; exact absurd h h0
  · rw [one_smul, one_smul] at h
    exfalso
    apply hne
    have : g + g' + g' = g' := by rw [h, zero_add]
    rw [add_assoc, add_self_eq_zero', add_zero] at this
    exact this

/-- At most `|GL| / ((|V| - 1)(|V| - 2))` maps send an independent pair to a given pair. -/
theorem two_point (g g' w w' : V) (hind : LinearIndependent (ZMod 2) ![g, g']) :
    Nat.card {D : V ≃ₗ[ZMod 2] V // D g = w ∧ D g' = w'} * ((Nat.card V - 1) * (Nat.card V - 2)) ≤
      Nat.card (V ≃ₗ[ZMod 2] V) := by
  have hV : Nat.card V = 2 ^ finrank (ZMod 2) V := by
    haveI := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := V), ZMod.card]
  have h := Sp277.card_fiber_mul_le (K := ZMod 2) ![g, g'] ![w, w'] hind
  have hprod : ∏ i : Fin 2, (Fintype.card (ZMod 2) ^ finrank (ZMod 2) V - Fintype.card (ZMod 2) ^ i.val) =
      (Nat.card V - 1) * (Nat.card V - 2) := by
    rw [Fin.prod_univ_two, ZMod.card, hV]
    simp
  rw [hprod] at h
  have hc : Nat.card {D : V ≃ₗ[ZMod 2] V // D g = w ∧ D g' = w'} =
      Nat.card {A : V ≃ₗ[ZMod 2] V // ∀ i, A (![g, g'] i) = ![w, w'] i} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun D => ?_)
    constructor
    · rintro ⟨h1, h2⟩ i
      fin_cases i
      · exact h1
      · exact h2
    · intro hD
      exact ⟨hD 0, hD 1⟩
  rw [hc]
  exact h

/-- **One pair.** -/
theorem pair_count (T : V → V) (g g' : V) (h0 : g ≠ 0) (h0' : g' ≠ 0) (hne : g ≠ g') :
    Nat.card {D : V ≃ₗ[ZMod 2] V // D g' = T (D g)} * (Nat.card V - 2) ≤ Nat.card (V ≃ₗ[ZMod 2] V) := by
  classical
  haveI := Fintype.ofFinite V
  haveI : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective (fun e => (e : V → V)) DFunLike.coe_injective
  have hind := indep2 g g' h0 h0' hne
  have hQ : 2 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨g, 0, h0⟩
  -- split by the value w = D g
  have hsig : Nat.card {D : V ≃ₗ[ZMod 2] V // D g' = T (D g)} =
      ∑ w : V, Nat.card {D : V ≃ₗ[ZMod 2] V // D g = w ∧ D g' = T w} := by
    rw [← Nat.card_sigma]
    refine Nat.card_congr ⟨fun D => ⟨D.1 g, D.1, rfl, D.2⟩, fun p => ⟨p.2.1, by rw [p.2.2.2, p.2.2.1]⟩, ?_, ?_⟩
    · intro D; rfl
    · rintro ⟨w, D, h1, h2⟩
      subst h1
      rfl
  have hzero : Nat.card {D : V ≃ₗ[ZMod 2] V // D g = 0 ∧ D g' = T 0} = 0 := by
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun D => h0 (by simpa using D.2.1)⟩
  have hsum : (∑ w : V, Nat.card {D : V ≃ₗ[ZMod 2] V // D g = w ∧ D g' = T w}) *
      ((Nat.card V - 1) * (Nat.card V - 2)) ≤ (Nat.card V - 1) * Nat.card (V ≃ₗ[ZMod 2] V) := by
    rw [Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : V)), hzero, zero_mul, zero_add]
    calc ∑ w ∈ Finset.univ.erase (0 : V), Nat.card {D : V ≃ₗ[ZMod 2] V // D g = w ∧ D g' = T w} *
          ((Nat.card V - 1) * (Nat.card V - 2))
        ≤ ∑ _w ∈ Finset.univ.erase (0 : V), Nat.card (V ≃ₗ[ZMod 2] V) :=
          Finset.sum_le_sum fun w _ => two_point g g' w (T w) hind
      _ = (Nat.card V - 1) * Nat.card (V ≃ₗ[ZMod 2] V) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul,
            ← Nat.card_eq_fintype_card (α := V)]
  rw [hsig]
  have hpos : 0 < Nat.card V - 1 := by omega
  have : (Nat.card V - 1) * ((∑ w : V, Nat.card {D : V ≃ₗ[ZMod 2] V // D g = w ∧ D g' = T w}) *
      (Nat.card V - 2)) ≤ (Nat.card V - 1) * Nat.card (V ≃ₗ[ZMod 2] V) := by
    calc _ = (∑ w : V, Nat.card {D : V ≃ₗ[ZMod 2] V // D g = w ∧ D g' = T w}) *
          ((Nat.card V - 1) * (Nat.card V - 2)) := by ring
      _ ≤ _ := hsum
  exact Nat.le_of_mul_le_mul_left this hpos

/-- **All triples.** The total number of incidences `(D, i, g, g')` with `g ≠ g'` in `G0` and
`D g' = T i (D g)`, times `|V| - 2`, is at most `|ι| * |G0|^2 * |GL(V)|`. Dividing by `|GL(V)|`: for a
uniformly random `D` the expected number of triples `(i, g, g')` with `D g' = T i (D g)` is at most
`|ι| |G0|^2 / (|V| - 2)`. -/
theorem triple_count {ι : Type*} [Fintype ι] [DecidableEq V] (T : ι → V → V) (G0 : Finset V) (h0 : (0 : V) ∉ G0) :
    (∑ i : ι, ∑ g ∈ G0, ∑ g' ∈ G0.erase g, Nat.card {D : V ≃ₗ[ZMod 2] V // D g' = T i (D g)}) *
        (Nat.card V - 2) ≤ Fintype.card ι * G0.card ^ 2 * Nat.card (V ≃ₗ[ZMod 2] V) := by
  rw [Finset.sum_mul]
  calc ∑ i : ι, (∑ g ∈ G0, ∑ g' ∈ G0.erase g, Nat.card {D : V ≃ₗ[ZMod 2] V // D g' = T i (D g)}) *
        (Nat.card V - 2)
      ≤ ∑ _i : ι, G0.card ^ 2 * Nat.card (V ≃ₗ[ZMod 2] V) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_mul]
        calc ∑ g ∈ G0, (∑ g' ∈ G0.erase g, Nat.card {D : V ≃ₗ[ZMod 2] V // D g' = T i (D g)}) *
              (Nat.card V - 2)
            ≤ ∑ _g ∈ G0, G0.card * Nat.card (V ≃ₗ[ZMod 2] V) := by
              refine Finset.sum_le_sum fun g hg => ?_
              rw [Finset.sum_mul]
              calc ∑ g' ∈ G0.erase g, Nat.card {D : V ≃ₗ[ZMod 2] V // D g' = T i (D g)} * (Nat.card V - 2)
                  ≤ ∑ _g' ∈ G0.erase g, Nat.card (V ≃ₗ[ZMod 2] V) := by
                    refine Finset.sum_le_sum fun g' hg' => ?_
                    have hg'0 : g' ≠ 0 := fun h => h0 (h ▸ (Finset.mem_of_mem_erase hg'))
                    have hg0 : g ≠ 0 := fun h => h0 (h ▸ hg)
                    exact pair_count (T i) g g' hg0 hg'0 (Finset.ne_of_mem_erase hg').symm
                _ = (G0.erase g).card * Nat.card (V ≃ₗ[ZMod 2] V) := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ G0.card * Nat.card (V ≃ₗ[ZMod 2] V) :=
                    Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))
          _ = G0.card ^ 2 * Nat.card (V ≃ₗ[ZMod 2] V) := by rw [Finset.sum_const, smul_eq_mul]; ring
    _ = Fintype.card ι * G0.card ^ 2 * Nat.card (V ≃ₗ[ZMod 2] V) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

end SP320

-- End of e1e5d782adbc/sp320/random_images.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_36383b91
