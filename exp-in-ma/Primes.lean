import Mathlib

/-
  exp-in-ma/Primes.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_956fa8ba.
-/

/-!
# A nonzero count is missed by some prime of a large enough set

Mathlib only. For the proof system of cut 3: a count between 1 and `2^m` cannot be divisible
by every prime of a set of more than `m` primes. So a verifier that checks a sum modulo every
prime of such a set, each prime of polynomial size, catches a nonzero count at some prime,
and never needs numbers of more than logarithmically many bits.
-/

namespace SP83

theorem prime_misses (n m : ℕ) (hn : n ≠ 0) (hle : n ≤ 2 ^ m) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hcard : m < P.card) : ∃ p ∈ P, ¬ p ∣ n := by
  by_contra hno
  have hall : ∀ p ∈ P, p ∣ n := fun p hp => by
    by_contra h
    exact hno ⟨p, hp, h⟩
  have hdvd : ∏ p ∈ P, p ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hall
  have hprod : 2 ^ P.card ≤ ∏ p ∈ P, p := by
    have := Finset.prod_le_prod (s := P) (f := fun _ => 2) (g := fun p => p)
      (fun p hp => (hP p hp).two_le)
    rw [Finset.prod_const] at this
    exact this
  have h1 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have h2 : 2 ^ (m + 1) ≤ 2 ^ P.card := Nat.pow_le_pow_right (by norm_num) hcard
  have h3 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  have h4 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-! ## Enough primes below a polynomial bound -/

theorem sq_le_two_pow (s : ℕ) (hs : 4 ≤ s) : s ^ 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith

/-- The central binomial coefficient is at most `(2n)` to the number of primes up to `2n`. -/
theorem centralBinom_le (n : ℕ) (hn : 0 < n) :
    (2 * n).choose n ≤ (2 * n) ^ ((Finset.range (2 * n + 1)).filter Nat.Prime).card := by
  have h := Nat.prod_pow_factorization_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  rw [← h, ← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_le_prod
  intro p _
  by_cases hp : p.Prime
  · simp only [hp, ite_true]
    exact Nat.pow_factorization_choose_le (by omega)
  · simp only [hp, ite_false, Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
    exact Nat.le_refl _

/-- There are more than `M` primes up to `2 (M + 2)^2`. -/
theorem many_primes (M : ℕ) :
    M < ((Finset.range (2 * (M + 2) ^ 2 + 1)).filter Nat.Prime).card := by
  by_contra hno
  have hπ : ((Finset.range (2 * (M + 2) ^ 2 + 1)).filter Nat.Prime).card ≤ M := by omega
  have hn : 0 < (M + 2) ^ 2 := by positivity
  have h1 : 4 ^ ((M + 2) ^ 2) ≤ (2 * (M + 2) ^ 2 + 1) * (2 * (M + 2) ^ 2).choose ((M + 2) ^ 2) :=
    Nat.four_pow_le_two_mul_add_one_mul_centralBinom ((M + 2) ^ 2)
  have h2 := centralBinom_le ((M + 2) ^ 2) hn
  have h3 : (2 * (M + 2) ^ 2) ^ ((Finset.range (2 * (M + 2) ^ 2 + 1)).filter Nat.Prime).card
      ≤ (2 * (M + 2) ^ 2) ^ M := Nat.pow_le_pow_right (by omega) hπ
  -- with s = 2M + 4: 4n = s^2 ≤ 2^s
  have hs : (2 * M + 4) ^ 2 ≤ 2 ^ (2 * M + 4) := sq_le_two_pow _ (by omega)
  have e4n : 4 * (M + 2) ^ 2 = (2 * M + 4) ^ 2 := by ring
  have hA : (2 * (M + 2) ^ 2 + 1) * (2 * (M + 2) ^ 2) ^ M ≤ (4 * (M + 2) ^ 2) ^ (M + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) M) (by nlinarith [hn])
  have hB : (4 * (M + 2) ^ 2) ^ (M + 1) ≤ 2 ^ ((2 * M + 4) * (M + 1)) := by
    rw [e4n, pow_mul]
    exact Nat.pow_le_pow_left hs (M + 1)
  have hC : 4 ^ ((M + 2) ^ 2) = 2 ^ ((2 * M + 4) * (M + 2)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  have hD : 2 ^ ((2 * M + 4) * (M + 1)) < 2 ^ ((2 * M + 4) * (M + 2)) :=
    Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have hE : 4 ^ ((M + 2) ^ 2) ≤ (2 * (M + 2) ^ 2 + 1) * (2 * (M + 2) ^ 2) ^ M :=
    h1.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  have := hE.trans (hA.trans hB)
  rw [hC] at this
  omega

/-- More than `m` primes in the range from `B0` to `2 (m + B0 + 2)^2`. -/
theorem primes_in_range (m B0 : ℕ) :
    m < ((Finset.range (2 * (m + B0 + 2) ^ 2 + 1)).filter
      (fun p => p.Prime ∧ B0 ≤ p)).card := by
  have h := many_primes (m + B0)
  have hsub : (Finset.range (2 * (m + B0 + 2) ^ 2 + 1)).filter Nat.Prime ⊆
      (Finset.range (2 * (m + B0 + 2) ^ 2 + 1)).filter (fun p => p.Prime ∧ B0 ≤ p)
        ∪ Finset.range B0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    by_cases hb : B0 ≤ p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h2, hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hc
  omega

end SP83

#print axioms SP83.prime_misses
#print axioms SP83.primes_in_range

-- End of exp-in-ma/Primes.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_956fa8ba
