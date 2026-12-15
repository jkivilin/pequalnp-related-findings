import SP319.Normal

/-
  e1e5d782adbc/sp319/lean/Count.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_d50cb7c5.
-/

/-!
# At least `1 + #zeros` multipliers at every point, from a normal-type basis
-/

namespace SP319

open Finset

variable {K : Type*} [CommRing K]

/-- `a` keeps the point with supports `x`, `y` on the product graph (in the coordinates given by `g`). -/
def Works (n : ℕ) (g : K) (x y : Finset (Fin n)) (a : K) : Prop :=
  ∃ x' y' : Finset (Fin n), a * Phi n g x = Phi n g x' ∧ a * Phi n g y = Phi n g y' ∧
    a * Phi n g (x ∩ y) = Phi n g (x' ∩ y')

/-- The properties of `g` that are needed: order dividing `n + 1`, the elements `g, ..., g^n` independent over
`F_2` (no nonempty subset sums to zero), and `g^0, ..., g^n` distinct. -/
def Good (n : ℕ) (g : K) : Prop :=
  g ^ (n + 1) = 1 ∧ (∀ s : Finset (Fin n), s.Nonempty → Phi n g s ≠ 0) ∧
    ∀ i j : ℕ, i ≤ n → j ≤ n → g ^ i = g ^ j → i = j

/-- **Count.** For a good `g` and every point `(x, y)` there are at least `1 + #{k : k ∉ x ∪ y}` different
multipliers that keep the point on the graph. -/
theorem normal_count [DecidableEq K] (n : ℕ) (g : K) (hg : Good n g) (x y : Finset (Fin n)) (h1' : g ^ (n + 1) = 1 := hg.1) :
    ∃ A : Finset K, (∀ a ∈ A, IsUnit a ∧ Works n g x y a) ∧ 1 + (Finset.univ \ (x ∪ y)).card ≤ A.card := by
  have hu : IsUnit g := IsUnit.of_mul_eq_one (g ^ n) (by rw [← pow_succ', h1'])
  obtain ⟨h1, -, h3⟩ := hg
  obtain ⟨hinj, hne⟩ := multipliers_distinct n g h3
  let Z : Finset (Fin n) := Finset.univ \ (x ∪ y)
  let A0 : Finset K := Z.image fun k : Fin n => g ^ (n - k.val)
  have hA0 : A0.card = Z.card := Finset.card_image_of_injective _ hinj
  have h1A : (1 : K) ∉ A0 := by
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    exact hne k hk
  refine ⟨insert 1 A0, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨isUnit_one, x, y, one_mul _, one_mul _, one_mul _⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      have hk' : k ∉ x ∪ y := (Finset.mem_sdiff.mp hk).2
      rw [Finset.mem_union] at hk'
      exact ⟨hu.pow _, shift_works n g h1 x y k (fun h => hk' (Or.inl h)) (fun h => hk' (Or.inr h))⟩
  · rw [Finset.card_insert_of_notMem h1A, hA0]
    show 1 + Z.card ≤ Z.card + 1
    omega

/-- `Good` passes through an injective ring homomorphism. -/
theorem good_map {L : Type*} [CommRing L] (e : K →+* L) (he : Function.Injective e) (n : ℕ) (g : K)
    (hg : Good n g) : Good n (e g) := by
  obtain ⟨h1, h2, h3⟩ := hg
  have hP : ∀ s : Finset (Fin n), Phi n (e g) s = e (Phi n g s) := by
    intro s
    unfold Phi
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_pow e g _).symm
  refine ⟨by rw [← map_pow, h1, map_one], fun s hs h => h2 s hs ?_, fun i j hi hj h => h3 i j hi hj ?_⟩
  · rw [hP] at h
    exact he (by rw [h, map_zero])
  · rw [← map_pow, ← map_pow] at h
    exact he h

end SP319

#print axioms SP319.normal_count
#print axioms SP319.good_map

-- End of e1e5d782adbc/sp319/lean/Count.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_d50cb7c5
