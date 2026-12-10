import Mathlib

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

end SP83

#print axioms SP83.prime_misses
