import Mathlib

/-
  nexp-cards/rungs/428946003e64/sp278b/T1Core.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_8f2294c9.
-/

/-!
Algebraic core of Lemma T1 (side project 278, card 428946003e64).

`N'` is the matrix with entries `(w e j) ^ (2 ^ t e)` over `F2[X]`. In T1, `w e j` is the reduced
power `(u_j)_{floor(e/c)}` and `t e = e mod c`; `det N' ≠ 0` is the Moore-determinant input.

* `bad_prime_dvd_det`: a seed `p` with a nonzero 0/1 kernel vector divides `det N'`.
* `card_bad_mul_le`: the bad monic irreducibles of degree `l` number at most `D / l`,
  with `D = ∑ e, d * 2 ^ t e` when every `w e j` has degree `≤ d`.
-/

open Polynomial

namespace SP278

/-- Over a field `K`, if an irreducible `p` divides every entry of `M *ᵥ (C ∘ c)` for a nonzero
constant vector `c`, then `p` divides `det M`. -/
theorem dvd_det_of_kernel {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n K[X]) (c : n → K) (hc : c ≠ 0) (p : K[X]) (hp : Irreducible p)
    (h : ∀ e, p ∣ ∑ j, M e j * C (c j)) : p ∣ M.det := by
  have := Fact.mk hp
  have hdeg : p.degree ≠ 0 := by
    intro h0
    exact hp.not_isUnit (isUnit_iff_degree_eq_zero.mpr h0)
  have hinj : Function.Injective (AdjoinRoot.of p) :=
    AdjoinRoot.of.injective_of_degree_ne_zero hdeg
  have hM : ((AdjoinRoot.mk p).mapMatrix M).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun j => AdjoinRoot.of p (c j), ?_, ?_⟩
    · intro h0
      apply hc
      funext j
      have hj := congrFun h0 j
      have : AdjoinRoot.of p (c j) = AdjoinRoot.of p 0 := by simpa using hj
      exact hinj this
    · funext e
      have he := (AdjoinRoot.mk_eq_zero).mpr (h e)
      simpa [Matrix.mulVec, dotProduct, map_sum, AdjoinRoot.mk_C] using he
  rw [← RingHom.map_det] at hM
  exact (AdjoinRoot.mk_eq_zero).mp hM

/-- T1, divisibility step: if the reduced powers `w e j` satisfy `p ∣ ∑ j, w e j * c j` for a
nonzero `c` over `F2`, then `p` divides `det N'`, `N' e j = (w e j) ^ (2 ^ t e)`. -/
theorem bad_prime_dvd_det {S : ℕ} (w : Fin S → Fin S → (ZMod 2)[X]) (t : Fin S → ℕ)
    (c : Fin S → ZMod 2) (hc : c ≠ 0) (p : (ZMod 2)[X]) (hp : Irreducible p)
    (h : ∀ e, p ∣ ∑ j, w e j * C (c j)) :
    p ∣ (Matrix.of fun e j => (w e j) ^ (2 ^ t e)).det := by
  apply dvd_det_of_kernel _ c hc p hp
  intro e
  have key : ∑ j, (Matrix.of fun e j => (w e j) ^ (2 ^ t e)) e j * C (c j)
      = (∑ j, w e j * C (c j)) ^ (2 ^ t e) := by
    rw [sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← C_pow, ZMod.pow_card_pow]
    rfl
  rw [key]
  exact dvd_pow (h e) (pow_ne_zero _ two_ne_zero)

/-- Degree of a determinant: at most the sum over rows of a row-wise degree bound. -/
theorem natDegree_det_le {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R[X]) (D : n → ℕ) (hD : ∀ i j, (M i j).natDegree ≤ D i) :
    M.det.natDegree ≤ ∑ i, D i := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_mul_le).trans ?_
  have h0 : (((Equiv.Perm.sign σ : ℤ) : R[X])).natDegree = 0 := natDegree_intCast _
  rw [h0, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ i, D (σ i) :=
        Finset.sum_le_sum fun i _ => hD (σ i) i
    _ = ∑ i, D i := Equiv.sum_comp σ D

/-- Distinct monic irreducible divisors of degree `l` of a nonzero `f`: `card * l ≤ natDegree f`. -/
theorem card_mul_le_natDegree {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0)
    (s : Finset K[X]) (l : ℕ)
    (hs : ∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.natDegree = l ∧ p ∣ f) :
    s.card * l ≤ f.natDegree := by
  have hprod : (∏ p ∈ s, p) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => (hs p hp).2.2.2
    intro p hp q hq hpq
    have hpI := (hs p hp).2.1
    rw [Function.onFun, hpI.coprime_iff_not_dvd]
    intro hdvd
    apply hpq
    have hassoc : Associated p q := hpI.associated_of_dvd (hs q hq).2.1 hdvd
    exact eq_of_monic_of_associated (hs p hp).1 (hs q hq).1 hassoc
  have hdeg := natDegree_le_of_dvd hprod hf
  rw [natDegree_prod_of_monic _ _ fun p hp => (hs p hp).1] at hdeg
  have hsum : ∑ p ∈ s, p.natDegree = s.card * l := by
    rw [Finset.sum_congr rfl fun p hp => (hs p hp).2.2.1, Finset.sum_const, smul_eq_mul]
  omega

/-- T1, counting step. If `det N' ≠ 0` and every `w e j` has degree `≤ d`, then any finset of bad
monic irreducible seeds of degree `l` has `card * l ≤ ∑ e, d * 2 ^ t e`. -/
theorem card_bad_mul_le {S : ℕ} (w : Fin S → Fin S → (ZMod 2)[X]) (t : Fin S → ℕ) (d l : ℕ)
    (hw : ∀ e j, (w e j).natDegree ≤ d)
    (hdet : (Matrix.of fun e j => (w e j) ^ (2 ^ t e)).det ≠ 0)
    (s : Finset (ZMod 2)[X])
    (hs : ∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.natDegree = l ∧
      ∃ c : Fin S → ZMod 2, c ≠ 0 ∧ ∀ e, p ∣ ∑ j, w e j * C (c j)) :
    s.card * l ≤ ∑ e, d * 2 ^ t e := by
  set M := Matrix.of fun e j => (w e j) ^ (2 ^ t e) with hMdef
  have hdegM : M.det.natDegree ≤ ∑ e, d * 2 ^ t e := by
    refine natDegree_det_le M (fun e => d * 2 ^ t e) fun e j => ?_
    refine (natDegree_pow_le).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (hw e j)
  refine (card_mul_le_natDegree hdet s l fun p hp => ?_).trans hdegM
  obtain ⟨hmon, hirr, hdl, c, hc, hdiv⟩ := hs p hp
  exact ⟨hmon, hirr, hdl, bad_prime_dvd_det w t c hc p hirr hdiv⟩

end SP278

#print axioms SP278.card_bad_mul_le
#print axioms SP278.bad_prime_dvd_det

-- End of nexp-cards/rungs/428946003e64/sp278b/T1Core.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_8f2294c9
