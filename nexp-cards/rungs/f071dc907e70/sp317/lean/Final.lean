import SP317.Count

/-!
# Hamming balls fail as off-origin samplers (card f071dc907e70)
-/

open SP317 in
theorem SP317.balls :
    ∀ n w : ℕ, 1 ≤ n → let F := ZMod 2; let B := Fin n → F; let V := B × B × B; let wt (u : B) := (Finset.univ.filter fun i : Fin n => u i ≠ 0).card; let wv (p : V) := wt p.1 + wt p.2.1 + wt p.2.2; let inG (p : V) := p.2.2 = p.1 * p.2.1; ((∀ M : B ≃ₗ[F] B, (∀ b : B, b ≠ 0 → w < wt b + wt (M b)) → ∃ A : V ≃ₗ[F] V, ∀ p : V, p ≠ 0 → wv p ≤ w → ¬ inG (A p)) ∧ ((∑ r ∈ Finset.Icc 2 w, (2 * n).choose r) < 2 ^ n - 1 → ∃ A : V ≃ₗ[F] V, ∀ p : V, p ≠ 0 → wv p ≤ w → ¬ inG (A p))) ∧ (n = 4 → w = 3 → ∃ A : V ≃ₗ[F] V, ∀ p : V, p ≠ 0 → wv p ≤ 3 → ¬ inG (A p)) := by
  intro n w hn F B V wt' wv inG
  refine ⟨⟨fun M hM => ⟨scr M, fun p hp hw => key w M hM p hp hw⟩, fun hc => ?_⟩, fun h4 h3 => ?_⟩
  · obtain ⟨M, hM⟩ := exists_M n w hn hc
    exact ⟨scr M, fun p hp hw => key w M hM p hp hw⟩
  · subst h4
    subst h3
    exact four

#print axioms SP317.balls
