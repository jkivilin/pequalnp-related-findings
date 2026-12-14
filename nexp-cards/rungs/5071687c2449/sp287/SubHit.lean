import Mathlib

/-
  nexp-cards/rungs/5071687c2449/sp287/SubHit.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_8d0825b6.
-/

/-!
# Card 5071687c2449: subspaces of dimension `2n + 1` are off-origin hitting sets

`V = B × B × B` with `B = Fin n → ZMod 2`, and the graph `hit p ↔ p.2.2 = p.1 * p.2.1`. For every subspace `W` of
dimension at least `2n + 1` and every invertible linear map `A`, some nonzero `x ∈ W` has `A x` on the graph.
-/

theorem sub_hit : ∀ n : ℕ,
    let B := Fin n → ZMod 2
    let V := B × B × B
    let hit := fun p : V => p.2.2 = p.1 * p.2.1
    ∀ W : Submodule (ZMod 2) V, 2 * n + 1 ≤ Module.finrank (ZMod 2) W →
      ∀ A : V ≃ₗ[ZMod 2] V, ∃ x ∈ W, x ≠ 0 ∧ hit (A x) := by
  intro n B V hit W hW A
  -- the subspace {(x, 0, 0)} of the graph
  let f : B →ₗ[ZMod 2] V := LinearMap.inl (ZMod 2) B (B × B)
  have hf : Function.Injective f := LinearMap.inl_injective
  have hT : Module.finrank (ZMod 2) (LinearMap.range f) = n := by
    rw [LinearMap.finrank_range_of_inj hf]
    simp [B]
  have hV : Module.finrank (ZMod 2) V = 3 * n := by
    simp [V, B, Module.finrank_prod]; ring
  have hW' : Module.finrank (ZMod 2) (W.map (A : V →ₗ[ZMod 2] V)) = Module.finrank (ZMod 2) W :=
    LinearEquiv.finrank_map_eq A W
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (W.map (A : V →ₗ[ZMod 2] V)) (LinearMap.range f)
  have hle : Module.finrank (ZMod 2) ((W.map (A : V →ₗ[ZMod 2] V)) ⊔ LinearMap.range f : Submodule (ZMod 2) V) ≤ 3 * n := by
    rw [← hV]; exact Submodule.finrank_le _
  have hpos : 0 < Module.finrank (ZMod 2) ((W.map (A : V →ₗ[ZMod 2] V)) ⊓ LinearMap.range f : Submodule (ZMod 2) V) := by
    omega
  have hne : ((W.map (A : V →ₗ[ZMod 2] V)) ⊓ LinearMap.range f : Submodule (ZMod 2) V) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hyW, hyT⟩ := Submodule.mem_inf.mp hy
  obtain ⟨x, hxW, hxy⟩ := Submodule.mem_map.mp hyW
  obtain ⟨b, hb⟩ := LinearMap.mem_range.mp hyT
  refine ⟨x, hxW, ?_, ?_⟩
  · rintro rfl
    apply hy0
    rw [← hxy]; exact map_zero _
  · have hAx : A x = y := hxy
    show (A x).2.2 = (A x).1 * (A x).2.1
    rw [hAx, ← hb]
    show (0 : B) = b * 0
    rw [mul_zero]

-- End of nexp-cards/rungs/5071687c2449/sp287/SubHit.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_8d0825b6
