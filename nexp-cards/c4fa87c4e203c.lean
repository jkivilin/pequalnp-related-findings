import Mathlib

/-
  nexp-cards/c4fa87c4e203c.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_efd6e31e.
-/

/-- Card 4fa87c4e203c, the counting core: programs `p` of lengths `len p ≤ n` satisfying Kraft's inequality (in the
integer form `Σ 2^(n - len p) ≤ 2^n`), each with `2^n` advice strings; the cylinder `C p a` of orientations
covered by program `p` with advice `a` has at most `|Ω| / 2^(n + len p + 1)` elements. Then all cylinders
together cover at most half of `Ω`. -/
theorem X {Ω P : Type} [Fintype Ω] [DecidableEq Ω] [Fintype P] (n : ℕ) (len : P → ℕ)
    (hlen : ∀ p, len p ≤ n) (kraft : ∑ p, 2 ^ (n - len p) ≤ 2 ^ n)
    (C : P → Fin (2 ^ n) → Finset Ω)
    (hC : ∀ p a, (C p a).card * 2 ^ (n + len p + 1) ≤ Fintype.card Ω) :
    2 * (Finset.univ.biUnion fun p => Finset.univ.biUnion (C p)).card ≤ Fintype.card Ω := by
  have h1 : (Finset.univ.biUnion fun p => Finset.univ.biUnion (C p)).card ≤ ∑ p, ∑ a, (C p a).card :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun p _ => Finset.card_biUnion_le))
  have h2 : ∀ p a, (C p a).card * 2 ^ (2 * n + 1) ≤ Fintype.card Ω * 2 ^ (n - len p) := by
    intro p a
    have e : (2 : ℕ) ^ (2 * n + 1) = 2 ^ (n + len p + 1) * 2 ^ (n - len p) := by
      rw [← pow_add]; congr 1; have := hlen p; omega
    rw [e, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (hC p a)
  have h3 : (∑ p, ∑ a, (C p a).card) * 2 ^ (2 * n + 1) ≤ Fintype.card Ω * 2 ^ (2 * n) := by
    calc (∑ p, ∑ a, (C p a).card) * 2 ^ (2 * n + 1)
        = ∑ p, ∑ a, (C p a).card * 2 ^ (2 * n + 1) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun p _ => Finset.sum_mul _ _ _)
      _ ≤ ∑ p, ∑ _a : Fin (2 ^ n), Fintype.card Ω * 2 ^ (n - len p) :=
          Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun a _ => h2 p a))
      _ = Fintype.card Ω * 2 ^ n * ∑ p, 2 ^ (n - len p) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ Fintype.card Ω * 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ kraft
      _ = Fintype.card Ω * 2 ^ (2 * n) := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have h4 : (Finset.univ.biUnion fun p => Finset.univ.biUnion (C p)).card * 2 ^ (2 * n + 1)
      ≤ Fintype.card Ω * 2 ^ (2 * n) := le_trans (Nat.mul_le_mul_right _ h1) h3
  have h5 : (2 * (Finset.univ.biUnion fun p => Finset.univ.biUnion (C p)).card) * 2 ^ (2 * n)
      ≤ Fintype.card Ω * 2 ^ (2 * n) := by
    calc (2 * (Finset.univ.biUnion fun p => Finset.univ.biUnion (C p)).card) * 2 ^ (2 * n)
        = (Finset.univ.biUnion fun p => Finset.univ.biUnion (C p)).card * 2 ^ (2 * n + 1) := by ring
      _ ≤ _ := h4
  exact Nat.le_of_mul_le_mul_right h5 (by positivity)

#print axioms X

-- End of nexp-cards/c4fa87c4e203c.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_efd6e31e
