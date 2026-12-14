import Mathlib

/-
  nexp-cards/rungs/c635b83bd49b/Cover.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_07922641.
-/

/-!
# The covering step behind perfect completeness (hub card c635b83bd49b)

`G` is any finite commutative group (the coin strings under XOR). If the rejecting set `B` of a verifier is so
small that `|B| ^ m * |G| < |G| ^ m`, there are `m` shifts such that every coin string is accepted under at least
one shift (`cover`). And for any shifts, a set `A` is hit under some shift by at most `m * |A|` strings (`few`),
which bounds the acceptance of a NO instance.
-/

namespace SP274

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Completeness: some choice of `m` shifts leaves no string rejected under all shifts. -/
theorem cover (B : Finset G) (m : ℕ) (h : B.card ^ m * Fintype.card G < Fintype.card G ^ m) :
    ∃ s : Fin m → G, ∀ ρ : G, ∃ i, ρ + s i ∉ B := by
  by_contra hno
  push_neg at hno
  have hsub : (Finset.univ : Finset (Fin m → G)) ⊆
      Finset.univ.biUnion (fun ρ : G => Fintype.piFinset (fun _ : Fin m => B.image (fun b => b - ρ))) := by
    intro s _
    obtain ⟨ρ, hρ⟩ := hno s
    refine Finset.mem_biUnion.mpr ⟨ρ, Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image.mpr ⟨ρ + s i, hρ i, by abel⟩
  have hcard := Finset.card_le_card hsub
  have hle : (Finset.univ.biUnion (fun ρ : G =>
      Fintype.piFinset (fun _ : Fin m => B.image (fun b => b - ρ)))).card ≤
      ∑ _ρ : G, B.card ^ m := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun ρ _ => ?_)
    rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left Finset.card_image_le m
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  have : ∑ _ρ : G, B.card ^ m = Fintype.card G * B.card ^ m := by
    simp [Finset.card_univ]
  rw [this] at hle
  have := hcard.trans hle
  rw [Nat.mul_comm] at this
  omega

/-- Soundness: under any `m` shifts, at most `m * |A|` strings land in `A`. -/
theorem few (A : Finset G) (m : ℕ) (s : Fin m → G) :
    (Finset.univ.filter fun ρ : G => ∃ i, ρ + s i ∈ A).card ≤ m * A.card := by
  have hsub : (Finset.univ.filter fun ρ : G => ∃ i, ρ + s i ∈ A) ⊆
      Finset.univ.biUnion (fun i : Fin m => A.image (fun a => a - s i)) := by
    intro ρ hρ
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hρ).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨ρ + s i, hi, by abel⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ i : Fin m, (A.image (fun a => a - s i)).card ≤ ∑ _i : Fin m, A.card :=
        Finset.sum_le_sum fun i _ => Finset.card_image_le
    _ = m * A.card := by simp

/-- The numbers on the card: error at most `1/(6R)` on `R`-bit tapes and `2R` shifts.
`|B| ≤ 2^R / (6R)` gives the hypothesis of `cover`. -/
theorem card_numbers (R : ℕ) (hR : 1 ≤ R) (b : ℕ) (hb : 6 * R * b ≤ 2 ^ R) :
    b ^ (2 * R) * 2 ^ R < (2 ^ R) ^ (2 * R) := by
  have h1 : (6 * R * b) ^ (2 * R) ≤ (2 ^ R) ^ (2 * R) := Nat.pow_le_pow_left hb _
  have h2 : (6 * R * b) ^ (2 * R) = (6 * R) ^ (2 * R) * b ^ (2 * R) := by rw [mul_pow]
  have h3 : 2 ^ R < (6 * R) ^ (2 * R) := by
    calc 2 ^ R < 6 ^ R := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ (6 * R) ^ R := Nat.pow_le_pow_left (by nlinarith) _
      _ ≤ (6 * R) ^ (2 * R) := Nat.pow_le_pow_right (by omega) (by omega)
  rcases Nat.eq_zero_or_pos (b ^ (2 * R)) with h0 | hpos
  · rw [h0, Nat.zero_mul]; positivity
  · calc b ^ (2 * R) * 2 ^ R < b ^ (2 * R) * (6 * R) ^ (2 * R) := Nat.mul_lt_mul_of_pos_left h3 hpos
      _ = (6 * R * b) ^ (2 * R) := by rw [h2, Nat.mul_comm]
      _ ≤ (2 ^ R) ^ (2 * R) := h1

end SP274

#print axioms SP274.cover
#print axioms SP274.few
#print axioms SP274.card_numbers

-- End of nexp-cards/rungs/c635b83bd49b/Cover.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_07922641
