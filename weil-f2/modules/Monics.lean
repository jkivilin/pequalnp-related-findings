import SP276.Count

/-!
# Monic polynomials of a given degree, signs, and the sum over a field as a sum over irreducibles
-/

namespace SP276

open Polynomial
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The monic polynomials of degree `d`. -/
noncomputable def monics (F : Type*) [Field F] [Fintype F] (d : ℕ) : Finset F[X] :=
  (Finset.univ : Finset (Fin d → F)).image (fun v => X ^ d + ∑ i : Fin d, C (v i) * X ^ (i : ℕ))

theorem mem_monics {d : ℕ} {p : F[X]} : p ∈ monics F d ↔ p.Monic ∧ p.natDegree = d := by
  unfold monics
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, -, rfl⟩
    have hlt : (∑ i : Fin d, C (v i) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) := Polynomial.degree_sum_fin_lt v
    refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · rintro ⟨hm, rfl⟩
    refine ⟨fun i => p.coeff i, Finset.mem_univ _, ?_⟩
    conv_rhs => rw [hm.as_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) p.natDegree]

/-- The sign of an element of `F`: `1` at zero, `-1` elsewhere. -/
noncomputable def sgn (z : F) : ℤ := if z = 0 then 1 else -1

theorem sgn_zero : sgn (0 : F) = 1 := by simp [sgn]

theorem sgn_add (h2 : ∀ z : F, z = 0 ∨ z = 1) [CharP F 2] (a b : F) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [sgn, h11]

theorem sgn_nsmul (h2 : ∀ z : F, z = 0 ∨ z = 1) [CharP F 2] (n : ℕ) (a : F) :
    sgn (n • a) = sgn a ^ n := by
  induction n with
  | zero => simp [sgn_zero]
  | succ n ih => rw [succ_nsmul, sgn_add h2, ih, pow_succ]

/-- Monic irreducible polynomials of degree `d` coprime to `Q`. -/
noncomputable def irrcop (Q : F[X]) (d : ℕ) : Finset F[X] :=
  (monics F d).filter fun π => Irreducible π ∧ IsCoprime π Q

theorem mem_irrcop {Q : F[X]} {d : ℕ} {π : F[X]} :
    π ∈ irrcop Q d ↔ (π.Monic ∧ π.natDegree = d) ∧ Irreducible π ∧ IsCoprime π Q := by
  unfold irrcop
  rw [Finset.mem_filter, mem_monics]

variable [CharP F 2] {K : Type*} [Field K] [Fintype K] [Algebra F K]

/-- **The sum over `K` as a sum over irreducible polynomials.** -/
theorem count {Q N : F[X]} (hQ : Q.Monic) (hN : N.natDegree < Q.natDegree) :
    (∑ x ∈ Finset.univ.filter (fun x : K => aeval x Q ≠ 0),
        sgn (Algebra.trace F K (aeval x N / aeval x Q))) =
      ∑ d ∈ (Module.finrank F K).divisors, ∑ π ∈ irrcop Q d,
        (d : ℤ) * sgn ((Module.finrank F K / d) • lam Q N π) := by
  have hkpos : 0 < Module.finrank F K := Module.finrank_pos
  -- pointwise
  have hpt : ∀ x ∈ Finset.univ.filter (fun x : K => aeval x Q ≠ 0),
      sgn (Algebra.trace F K (aeval x N / aeval x Q)) =
        sgn ((Module.finrank F K / (minpoly F x).natDegree) • lam Q N (minpoly F x)) := by
    intro x hx
    rw [trace_eq hQ hN x (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hpt]
  -- group by the minimal polynomial
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : K => aeval x Q ≠ 0),
      minpoly F x ∈ (Module.finrank F K).divisors.biUnion (irrcop Q) := by
    intro x hx
    have hxi : IsIntegral F x := IsIntegral.of_finite F x
    refine Finset.mem_biUnion.mpr ⟨(minpoly F x).natDegree, ?_, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨minpoly.degree_dvd hxi, hkpos.ne'⟩
    · exact mem_irrcop.mpr ⟨⟨minpoly.monic hxi, rfl⟩, minpoly.irreducible hxi,
        minpoly_coprime x (Finset.mem_filter.mp hx).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun π hπ => ?_
    obtain ⟨⟨hm, hdeg⟩, hirr, hcop⟩ := mem_irrcop.mp hπ
    have hfil : (Finset.univ.filter (fun x : K => aeval x Q ≠ 0)).filter (fun x => minpoly F x = π) =
        Finset.univ.filter fun x : K => minpoly F x = π := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hx
      obtain ⟨a, b, hab⟩ := hcop
      have h0 : aeval x π = 0 := by rw [← hx]; exact minpoly.aeval F x
      have := congrArg (aeval x) hab
      simp only [map_add, map_mul, h0, mul_zero, zero_add, map_one] at this
      exact right_ne_zero_of_mul_eq_one this
    rw [hfil]
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : K => minpoly F x = π),
        sgn ((Module.finrank F K / (minpoly F x).natDegree) • lam Q N (minpoly F x)) =
          sgn ((Module.finrank F K / d) • lam Q N π) := by
      intro x hx
      rw [(Finset.mem_filter.mp hx).2, hdeg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      card_fiber hirr hm (by rw [hdeg]; exact (Nat.mem_divisors.mp hd).1), hdeg, nsmul_eq_mul]
  · intro d1 _ d2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro π h1 h2
    exact hne ((mem_irrcop.mp h1).1.2.symm.trans (mem_irrcop.mp h2).1.2)

end SP276

#print axioms SP276.mem_monics
#print axioms SP276.count
