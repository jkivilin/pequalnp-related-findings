import Mathlib

/-
  nexp-cards/rungs/b9ccbf08171e/sp334/lean/SubfieldWidth.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_710edab2.
-/

/-!
Side project 334, card b9ccbf08171e: the subfield-lattice step for n = 2pq.

In a finite field `K` with `[K : F2] = 2pq` (p, q distinct odd primes), among any six intermediate
fields two are comparable.  With the exclusion lemmas of `BalancedForms.lean` (applied to the six
fields `F2(u_a/u_b)` of a 4-set of basis vectors) this is the counting step of the 2pq answer.
-/

open Polynomial

namespace SP334

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

theorem pow_finrank_of_mem (A : IntermediateField (ZMod 2) K) {x : K} (hx : x ∈ A) :
    x ^ (2 ^ Module.finrank (ZMod 2) A) = x := by
  classical
  have hcard : Fintype.card A = 2 ^ Module.finrank (ZMod 2) A := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := A), ZMod.card]
  have h := FiniteField.pow_card (⟨x, hx⟩ : A)
  rw [hcard] at h
  have h2 := congrArg (fun y : A => (y : K)) h
  simpa using h2

theorem mem_of_pow_finrank (B : IntermediateField (ZMod 2) K) {y : K}
    (hy : y ^ (2 ^ Module.finrank (ZMod 2) B) = y) : y ∈ B := by
  classical
  by_contra hyB
  have hb : 0 < Module.finrank (ZMod 2) B := Module.finrank_pos
  have hN1 : 1 < 2 ^ Module.finrank (ZMod 2) B := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hb)
  have hP : (X ^ (2 ^ Module.finrank (ZMod 2) B) - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero hN1
  let Z : Finset K := insert y ((Finset.univ : Finset B).image (fun z : B => (z : K)))
  have hZ : Z.val ⊆ (X ^ (2 ^ Module.finrank (ZMod 2) B) - X : K[X]).roots := by
    intro a ha
    rw [mem_roots hP, IsRoot, eval_sub, eval_pow, eval_X]
    have ha' : a ∈ Z := Finset.mem_val.mp ha
    rcases Finset.mem_insert.mp ha' with rfl | h
    · rw [hy, sub_self]
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp h
      rw [pow_finrank_of_mem B z.2, sub_self]
  have hcard : Z.card = 2 ^ Module.finrank (ZMod 2) B + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_univ, Module.card_eq_pow_finrank (K := ZMod 2) (V := B), ZMod.card]
    intro h
    obtain ⟨z, -, hz⟩ := Finset.mem_image.mp h
    exact hyB (hz ▸ z.2)
  have := card_le_degree_of_subset_roots hZ
  rw [hcard, natDegree_X_pow_sub_X hN1] at this
  omega

theorem le_of_finrank_dvd (A B : IntermediateField (ZMod 2) K)
    (h : Module.finrank (ZMod 2) A ∣ Module.finrank (ZMod 2) B) : A ≤ B := by
  intro x hx
  apply mem_of_pow_finrank B
  obtain ⟨m, hm⟩ := h
  have hx' := pow_finrank_of_mem A hx
  have key : ∀ k : ℕ, x ^ ((2 ^ Module.finrank (ZMod 2) A) ^ k) = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, hx']
  rw [hm, pow_mul]
  exact key m

theorem finrank_dvd (A : IntermediateField (ZMod 2) K) :
    Module.finrank (ZMod 2) A ∣ Module.finrank (ZMod 2) K :=
  ⟨Module.finrank A K, (Module.finrank_mul_finrank (ZMod 2) A K).symm⟩

/-- A divisor of `2pq` divides `d'` as soon as each of `2, p, q` dividing it divides `d'`. -/
theorem dvd_of_primes_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) {d d' : ℕ} (hd : d ∣ 2 * p * q) (hd'0 : d' ≠ 0)
    (h2 : 2 ∣ d → 2 ∣ d') (hP : p ∣ d → p ∣ d') (hQ : q ∣ d → q ∣ d') : d ∣ d' := by
  have h0 : 2 * p * q ≠ 0 := by
    have := hp.pos
    have := hq.pos
    positivity
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h0 (zero_dvd_iff.mp hd)
  rw [← Nat.factorization_le_iff_dvd hd0 hd'0]
  intro r
  have hle := (Nat.factorization_le_iff_dvd hd0 h0).mpr hd r
  have hfac : (2 * p * q).factorization r ≤ 1 := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero two_ne_zero hp.ne_zero) hq.ne_zero,
      Nat.factorization_mul (by norm_num) hp.ne_zero, Nat.prime_two.factorization,
      hp.factorization, hq.factorization]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  by_cases hrd : r ∣ d
  · by_cases hr : r.Prime
    · have hr3 : r = 2 ∨ r = p ∨ r = q := by
        have hr' : r ∣ 2 * p * q := dvd_trans hrd hd
        rcases (Nat.Prime.dvd_mul hr).mp hr' with h | h
        · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
      have hrd' : r ∣ d' := by
        rcases hr3 with rfl | rfl | rfl
        · exact h2 hrd
        · exact hP hrd
        · exact hQ hrd
      have := (hr.dvd_iff_one_le_factorization hd'0).mp hrd'
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime d hr]
  · simp [Nat.factorization_eq_zero_of_not_dvd hrd]

/-- Chains covering the eight divisors of `2pq` (bits: `2 | d`, `p | d`, `q | d`):
`{1, 2, 2p, 2pq}`, `{p, pq}`, `{q, 2q}`. -/
def chainIdx : Bool × Bool × Bool → Fin 3
  | (false, true, _) => 1
  | (_, false, true) => 2
  | _ => 0

def le3 (a b : Bool × Bool × Bool) : Prop :=
  (a.1 = true → b.1 = true) ∧ (a.2.1 = true → b.2.1 = true) ∧ (a.2.2 = true → b.2.2 = true)

instance (a b : Bool × Bool × Bool) : Decidable (le3 a b) := by
  unfold le3; infer_instance

theorem chain_comparable : ∀ a b : Bool × Bool × Bool, chainIdx a = chainIdx b → le3 a b ∨ le3 b a := by
  decide

/-- Among six intermediate fields of `K`, `[K : F2] = 2pq`, two are comparable. -/
theorem exists_le_of_finrank_eq_two_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hK : Module.finrank (ZMod 2) K = 2 * p * q)
    (F : Fin 6 → IntermediateField (ZMod 2) K) : ∃ e e', e ≠ e' ∧ F e ≤ F e' := by
  let bits : ℕ → Bool × Bool × Bool := fun d => (decide (2 ∣ d), decide (p ∣ d), decide (q ∣ d))
  let g : Fin 6 → Fin 3 := fun e => chainIdx (bits (Module.finrank (ZMod 2) (F e)))
  obtain ⟨e, e', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hdvd : ∀ a b : Fin 6, le3 (bits (Module.finrank (ZMod 2) (F a)))
      (bits (Module.finrank (ZMod 2) (F b))) → F a ≤ F b := by
    intro a b hab
    apply le_of_finrank_dvd
    obtain ⟨h2, hP, hQ⟩ := hab
    simp only [bits, decide_eq_true_eq] at h2 hP hQ
    exact dvd_of_primes_dvd hp hq hp2 hq2 hpq (hK ▸ finrank_dvd (F a))
      (Module.finrank_pos (R := ZMod 2) (M := F b)).ne' h2 hP hQ
  rcases chain_comparable _ _ heq with h | h
  · exact ⟨e, e', hne, hdvd e e' h⟩
  · exact ⟨e', e, hne.symm, hdvd e' e h⟩

end SP334

-- End of nexp-cards/rungs/b9ccbf08171e/sp334/lean/SubfieldWidth.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_710edab2
