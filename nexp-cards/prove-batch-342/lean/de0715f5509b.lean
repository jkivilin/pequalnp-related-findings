import Mathlib

/-- Task og-de0715f5509b: the statement is copied from the task. -/
theorem X :
∀ d m : ℕ, ∀ f : Fin (2^d) → Fin m, ∀ z : Fin m, (∃ i, f i = z) → ((Finset.univ.image f).filter (fun x ↦ x ≠ z)).card + 1 ≤ 2^d
 := by
  intro d m f z hz
  have hmem : z ∈ Finset.univ.image f := by
    obtain ⟨i, hi⟩ := hz
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  rw [Finset.filter_ne', Finset.card_erase_of_mem hmem]
  have h1 : (Finset.univ.image f).card ≤ 2 ^ d := by
    calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin (2 ^ d))).card := Finset.card_image_le
      _ = 2 ^ d := by simp
  have h2 : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.mpr ⟨z, hmem⟩
  omega

