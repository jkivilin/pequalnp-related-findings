import Mathlib

/-
  nexp-cards/rungs/b9ccbf08171e/sp335/lean/FourForm4pq_check.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_8cbfe149.
-/

/-!
Side project 334, card b9ccbf08171e: the two algebraic lemmas behind the 2pq answer.

`F` is a finite field mapping into `K` (think `F = F2(u_i/u_j)`), `K` has `2 = 0`, and
`B : K → K → ZMod 2` is alternating and `F`-balanced: `B (c x) y = B x (c y)`.

* `opp_excl`: `B x (c x) = 0` for every `c` in `F` (square root in `F`, then alternation).
  For `B = T(u_i,u_j,-,-)` and `x = u_k`, `c = u_l/u_k ∈ F` this is the opposite-ratio exclusion.
* `radical_mul`: the radical of `B` is closed under multiplication by `F`.
* `index_two_vanish`: if `B` is biadditive, `u` lies in its radical and `K` is spanned over `F`
  by `u` and one further vector `v` (index 2), then `B = 0`.
-/

namespace SP335

variable {K F : Type*} [Field K] [Field F] [Finite F] [Algebra F K]

theorem exists_mul_self_eq (h2 : (2 : K) = 0) (c : F) : ∃ s : F, s * s = c := by
  have hF : (2 : F) = 0 := by
    apply (algebraMap F K).injective
    rw [map_ofNat, h2, map_zero]
  have hinj : Function.Injective (fun s : F => s * s) := by
    intro a b hab
    simp only at hab
    have e : (a + b) * (a + b) = 0 := by
      have : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by ring
      rw [this, hab, hF]
      have : b * b + b * b = 2 * (b * b) := by ring
      rw [this, hF]
      ring
    have hab0 : a + b = 0 := mul_self_eq_zero.mp e
    have hb : b + b = 0 := by
      have : b + b = 2 * b := by ring
      rw [this, hF, zero_mul]
    calc a = (a + b) - b := by ring
      _ = -b := by rw [hab0, zero_sub]
      _ = b := by
        have : -b = -b + (b + b) := by rw [hb, add_zero]
        rw [this]
        ring
  exact Finite.injective_iff_surjective.mp hinj c

theorem opp_excl (h2 : (2 : K) = 0) (B : K → K → ZMod 2)
    (halt : ∀ x, B x x = 0)
    (hbal : ∀ c : F, ∀ x y, B (algebraMap F K c * x) y = B x (algebraMap F K c * y))
    (c : F) (x : K) : B x (algebraMap F K c * x) = 0 := by
  obtain ⟨s, hs⟩ := exists_mul_self_eq (K := K) h2 c
  rw [← hs, map_mul, mul_assoc, ← hbal s x (algebraMap F K s * x)]
  exact halt _

omit [Finite F] in
/-- The radical is closed under `F`: with `u = u_i` (in the radical of `B_ij` by alternation of `T`)
and `c u_i = u_k`, this kills every 4-set with `u_k/u_i ∈ F2(u_i/u_j)` (adjacent-ratio exclusion). -/
theorem radical_mul (B : K → K → ZMod 2)
    (hbal : ∀ c : F, ∀ x y, B (algebraMap F K c * x) y = B x (algebraMap F K c * y))
    (u : K) (hu : ∀ y, B u y = 0) (c : F) (y : K) : B (algebraMap F K c * u) y = 0 := by
  rw [hbal, hu]

theorem index_two_vanish (h2 : (2 : K) = 0) (B : K → K → ZMod 2)
    (hadd1 : ∀ x x' y, B (x + x') y = B x y + B x' y)
    (hadd2 : ∀ x y y', B x (y + y') = B x y + B x y')
    (halt : ∀ x, B x x = 0)
    (hbal : ∀ c : F, ∀ x y, B (algebraMap F K c * x) y = B x (algebraMap F K c * y))
    (u v : K) (hu : ∀ y, B u y = 0)
    (hspan : ∀ y : K, ∃ a b : F, y = algebraMap F K a * u + algebraMap F K b * v) :
    ∀ x y, B x y = 0 := by
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  have hsymm : ∀ x y, B x y = B y x := by
    intro x y
    have h := halt (x + y)
    rw [hadd1, hadd2, hadd2, halt x, halt y, zero_add, add_zero] at h
    rw [eq_neg_of_add_eq_zero_left h, hneg]
  have hrad : ∀ (a : F) (y : K), B (algebraMap F K a * u) y = 0 := by
    intro a y
    rw [hbal, hu]
  intro x y
  obtain ⟨a, b, rfl⟩ := hspan x
  obtain ⟨c, d, rfl⟩ := hspan y
  rw [hadd1, hrad, zero_add, hadd2]
  have t1 : B (algebraMap F K b * v) (algebraMap F K c * u) = 0 := by
    rw [hsymm, hrad]
  have t2 : B (algebraMap F K b * v) (algebraMap F K d * v) = 0 := by
    rw [hbal, ← mul_assoc, ← map_mul]
    exact opp_excl h2 B halt hbal (b * d) v
  rw [t1, t2, add_zero]

end SP335

/-!
Side project 334, card b9ccbf08171e: the subfield-lattice step for n = 2pq.

In a finite field `K` with `[K : F2] = 2pq` (p, q distinct odd primes), among any six intermediate
fields two are comparable.  With the exclusion lemmas of `BalancedForms.lean` (applied to the six
fields `F2(u_a/u_b)` of a 4-set of basis vectors) this is the counting step of the 2pq answer.
-/

open Polynomial

namespace SP335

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

end SP335

namespace SP335

section Glue

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

/-- The field `F2(u_i/u_j)`. -/
noncomputable abbrev rf {ι : Type*} (u : Module.Basis ι (ZMod 2) K) (i j : ι) : IntermediateField (ZMod 2) K :=
  IntermediateField.adjoin (ZMod 2) {u i / u j}

omit [Fintype K] in
theorem two_eq_zero_K : (2 : K) = 0 := by
  have h : (algebraMap (ZMod 2) K) (2 : ZMod 2) = 2 := map_ofNat _ 2
  rw [show (2 : ZMod 2) = 0 from rfl, map_zero] at h
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/b9ccbf08171e/sp335/lean/FourForm4pq_check.lean · wm__gh_jkivilin_8cbfe149_1
  exact h.symm

omit [Fintype K] in
theorem perm_vec (T : K [⋀^Fin 4]→ₗ[ZMod 2] ZMod 2) (w : Fin 4 → K) (τ : Fin 4 → Fin 4)
    (hτ : Function.Bijective τ) : T ![w (τ 0), w (τ 1), w (τ 2), w (τ 3)] = T w := by
  have hw : ![w (τ 0), w (τ 1), w (τ 2), w (τ 3)] = w ∘ ⇑(Equiv.ofBijective τ hτ) := by
    funext x
    fin_cases x <;> rfl
  rw [hw, T.map_perm]
  have hneg : ∀ z : ZMod 2, -z = z := by decide
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective τ hτ)) with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, hneg]

variable {ι : Type*} (u : Module.Basis ι (ZMod 2) K) (T : K [⋀^Fin 4]→ₗ[ZMod 2] ZMod 2)
  (hT : ∀ i j : ι, i ≠ j → ∀ c ∈ IntermediateField.adjoin (ZMod 2) {u i / u j},
      ∀ x y : K, T ![u i, u j, c * x, y] = T ![u i, u j, x, c * y])
include hT

theorem bal (i j : ι) (hij : i ≠ j) : ∀ c : rf u i j, ∀ x y : K,
    T ![u i, u j, algebraMap (rf u i j) K c * x, y] = T ![u i, u j, x, algebraMap (rf u i j) K c * y] :=
  fun c x y => hT i j hij c c.2 x y

omit hT in
theorem alt_xx (i j : ι) (x : K) : T ![u i, u j, x, x] = 0 :=
  T.map_eq_zero_of_eq ![u i, u j, x, x] (i := 2) (j := 3) rfl (by decide)

omit hT in
theorem rad_i (i j : ι) (y : K) : T ![u i, u j, u i, y] = 0 :=
  T.map_eq_zero_of_eq ![u i, u j, u i, y] (i := 0) (j := 2) rfl (by decide)

omit hT in
theorem rad_j (i j : ι) (y : K) : T ![u i, u j, u j, y] = 0 :=
  T.map_eq_zero_of_eq ![u i, u j, u j, y] (i := 1) (j := 2) rfl (by decide)

theorem z_opp (i j k l : ι) (hij : i ≠ j) (h : u l / u k ∈ rf u i j) :
    T ![u i, u j, u k, u l] = 0 := by
  have := opp_excl (two_eq_zero_K (K := K)) (fun x y => T ![u i, u j, x, y]) (alt_xx u T i j)
    (bal u T hT i j hij) ⟨u l / u k, h⟩ (u k)
  have e : algebraMap (rf u i j) K ⟨u l / u k, h⟩ * u k = u l := by
    rw [IntermediateField.algebraMap_apply]
    exact div_mul_cancel₀ _ (u.ne_zero k)
  simpa only [e] using this

theorem z_adj_i (i j k l : ι) (hij : i ≠ j) (h : u k / u i ∈ rf u i j) :
    T ![u i, u j, u k, u l] = 0 := by
  have := radical_mul (fun x y => T ![u i, u j, x, y]) (bal u T hT i j hij) (u i)
    (rad_i u T i j) ⟨u k / u i, h⟩ (u l)
  have e : algebraMap (rf u i j) K ⟨u k / u i, h⟩ * u i = u k := by
    rw [IntermediateField.algebraMap_apply]
    exact div_mul_cancel₀ _ (u.ne_zero i)
  simpa only [e] using this

theorem z_adj_j (i j k l : ι) (hij : i ≠ j) (h : u k / u j ∈ rf u i j) :
    T ![u i, u j, u k, u l] = 0 := by
  have := radical_mul (fun x y => T ![u i, u j, x, y]) (bal u T hT i j hij) (u j)
    (rad_j u T i j) ⟨u k / u j, h⟩ (u l)
  have e : algebraMap (rf u i j) K ⟨u k / u j, h⟩ * u j = u k := by
    rw [IntermediateField.algebraMap_apply]
    exact div_mul_cancel₀ _ (u.ne_zero j)
  simpa only [e] using this

omit hT in
theorem gen_mem (x y : ι) : u x / u y ∈ rf u x y := IntermediateField.mem_adjoin_simple_self _ _

omit hT in
theorem inv_gen_mem {x y : ι} {A : IntermediateField (ZMod 2) K} (h : u x / u y ∈ A) :
    u y / u x ∈ A := by
  have := A.inv_mem h
  rwa [inv_div] at this

end Glue

end SP335

namespace SP335

section Main

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

/-- Six intermediate fields of `K` contain a comparable pair as soon as any six divisors of
`[K : F2]` contain a pair `d ∣ d'`. -/
theorem exists_le_of_width (hn : ∀ d : Fin 6 → ℕ, (∀ e, d e ∣ Module.finrank (ZMod 2) K) →
      ∃ e e', e ≠ e' ∧ d e ∣ d e')
    (F : Fin 6 → IntermediateField (ZMod 2) K) : ∃ e e', e ≠ e' ∧ F e ≤ F e' := by
  obtain ⟨e, e', hne, h⟩ := hn (fun e => Module.finrank (ZMod 2) (F e)) (fun e => finrank_dvd (F e))
  exact ⟨e, e', hne, le_of_finrank_dvd _ _ h⟩

/-- General form: if among any six divisors of `n = [K : F2]` one divides another, then every
alternating binary 4-form `T` with each `T(u_i,u_j,-,-)` balanced over `F2(u_i/u_j)` vanishes. -/
theorem fourform_vanish_of_width
    (hn : ∀ d : Fin 6 → ℕ, (∀ e, d e ∣ Module.finrank (ZMod 2) K) → ∃ e e', e ≠ e' ∧ d e ∣ d e')
    {ι : Type*} (u : Module.Basis ι (ZMod 2) K) (T : K [⋀^Fin 4]→ₗ[ZMod 2] ZMod 2)
    (hT : ∀ i j : ι, i ≠ j → ∀ c ∈ IntermediateField.adjoin (ZMod 2) {u i / u j},
      ∀ x y : K, T ![u i, u j, c * x, y] = T ![u i, u j, x, c * y]) :
    T = 0 := by
  refine Module.Basis.ext_alternating u (fun v hv => ?_)
  change T (fun i => u (v i)) = 0
  have hw : (fun i => u (v i)) = ![u (v 0), u (v 1), u (v 2), u (v 3)] := by
    funext x
    fin_cases x <;> rfl
  rw [hw]
  obtain ⟨e, e', hne, hle⟩ := exists_le_of_width hn
    ![rf u (v 0) (v 1), rf u (v 0) (v 2), rf u (v 0) (v 3), rf u (v 1) (v 2), rf u (v 1) (v 3),
      rf u (v 2) (v 3)]
  fin_cases e <;> fin_cases e' <;> (try exact absurd rfl hne)
  · -- edge 0 = (0,1) has its field inside edge 1 = (0,2)
    have hm : u (v 0) / u (v 1) ∈ rf u (v 0) (v 2) := hle (gen_mem u (v 0) (v 1))
    have hij : v 0 ≠ v 2 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 0) (v 2) (v 1) (v 3) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 2, 1, 3] (by decide)]
    exact h0
  · -- edge 0 = (0,1) has its field inside edge 2 = (0,3)
    have hm : u (v 0) / u (v 1) ∈ rf u (v 0) (v 3) := hle (gen_mem u (v 0) (v 1))
    have hij : v 0 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 0) (v 3) (v 1) (v 2) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 3, 1, 2] (by decide)]
    exact h0
  · -- edge 0 = (0,1) has its field inside edge 3 = (1,2)
    have hm : u (v 0) / u (v 1) ∈ rf u (v 1) (v 2) := hle (gen_mem u (v 0) (v 1))
    have hij : v 1 ≠ v 2 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 1) (v 2) (v 0) (v 3) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![1, 2, 0, 3] (by decide)]
    exact h0
  · -- edge 0 = (0,1) has its field inside edge 4 = (1,3)
    have hm : u (v 0) / u (v 1) ∈ rf u (v 1) (v 3) := hle (gen_mem u (v 0) (v 1))
    have hij : v 1 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 1) (v 3) (v 0) (v 2) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![1, 3, 0, 2] (by decide)]
    exact h0
  · -- edge 0 = (0,1) has its field inside edge 5 = (2,3)
    have hm : u (v 0) / u (v 1) ∈ rf u (v 2) (v 3) := hle (gen_mem u (v 0) (v 1))
    have hij : v 2 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_opp u T hT (v 2) (v 3) (v 1) (v 0) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![2, 3, 1, 0] (by decide)]
    exact h0
  · -- edge 1 = (0,2) has its field inside edge 0 = (0,1)
    have hm : u (v 0) / u (v 2) ∈ rf u (v 0) (v 1) := hle (gen_mem u (v 0) (v 2))
    have hij : v 0 ≠ v 1 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 0) (v 1) (v 2) (v 3) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 1, 2, 3] (by decide)]
    exact h0
  · -- edge 1 = (0,2) has its field inside edge 2 = (0,3)
    have hm : u (v 0) / u (v 2) ∈ rf u (v 0) (v 3) := hle (gen_mem u (v 0) (v 2))
    have hij : v 0 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 0) (v 3) (v 2) (v 1) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 3, 2, 1] (by decide)]
    exact h0
  · -- edge 1 = (0,2) has its field inside edge 3 = (1,2)
    have hm : u (v 0) / u (v 2) ∈ rf u (v 1) (v 2) := hle (gen_mem u (v 0) (v 2))
    have hij : v 1 ≠ v 2 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 1) (v 2) (v 0) (v 3) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![1, 2, 0, 3] (by decide)]
    exact h0
  · -- edge 1 = (0,2) has its field inside edge 4 = (1,3)
    have hm : u (v 0) / u (v 2) ∈ rf u (v 1) (v 3) := hle (gen_mem u (v 0) (v 2))
    have hij : v 1 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_opp u T hT (v 1) (v 3) (v 2) (v 0) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![1, 3, 2, 0] (by decide)]
    exact h0
  · -- edge 1 = (0,2) has its field inside edge 5 = (2,3)
    have hm : u (v 0) / u (v 2) ∈ rf u (v 2) (v 3) := hle (gen_mem u (v 0) (v 2))
    have hij : v 2 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 2) (v 3) (v 0) (v 1) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![2, 3, 0, 1] (by decide)]
    exact h0
  · -- edge 2 = (0,3) has its field inside edge 0 = (0,1)
    have hm : u (v 0) / u (v 3) ∈ rf u (v 0) (v 1) := hle (gen_mem u (v 0) (v 3))
    have hij : v 0 ≠ v 1 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 0) (v 1) (v 3) (v 2) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 1, 3, 2] (by decide)]
    exact h0
  · -- edge 2 = (0,3) has its field inside edge 1 = (0,2)
    have hm : u (v 0) / u (v 3) ∈ rf u (v 0) (v 2) := hle (gen_mem u (v 0) (v 3))
    have hij : v 0 ≠ v 2 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 0) (v 2) (v 3) (v 1) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 2, 3, 1] (by decide)]
    exact h0
  · -- edge 2 = (0,3) has its field inside edge 3 = (1,2)
    have hm : u (v 0) / u (v 3) ∈ rf u (v 1) (v 2) := hle (gen_mem u (v 0) (v 3))
    have hij : v 1 ≠ v 2 := fun h => absurd (hv h) (by decide)
    have h0 := z_opp u T hT (v 1) (v 2) (v 3) (v 0) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![1, 2, 3, 0] (by decide)]
    exact h0
  · -- edge 2 = (0,3) has its field inside edge 4 = (1,3)
    have hm : u (v 0) / u (v 3) ∈ rf u (v 1) (v 3) := hle (gen_mem u (v 0) (v 3))
    have hij : v 1 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 1) (v 3) (v 0) (v 2) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![1, 3, 0, 2] (by decide)]
    exact h0
  · -- edge 2 = (0,3) has its field inside edge 5 = (2,3)
    have hm : u (v 0) / u (v 3) ∈ rf u (v 2) (v 3) := hle (gen_mem u (v 0) (v 3))
    have hij : v 2 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 2) (v 3) (v 0) (v 1) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![2, 3, 0, 1] (by decide)]
    exact h0
  · -- edge 3 = (1,2) has its field inside edge 0 = (0,1)
    have hm : u (v 1) / u (v 2) ∈ rf u (v 0) (v 1) := hle (gen_mem u (v 1) (v 2))
    have hij : v 0 ≠ v 1 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 0) (v 1) (v 2) (v 3) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 1, 2, 3] (by decide)]
    exact h0
  · -- edge 3 = (1,2) has its field inside edge 1 = (0,2)
    have hm : u (v 1) / u (v 2) ∈ rf u (v 0) (v 2) := hle (gen_mem u (v 1) (v 2))
    have hij : v 0 ≠ v 2 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 0) (v 2) (v 1) (v 3) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 2, 1, 3] (by decide)]
    exact h0
  · -- edge 3 = (1,2) has its field inside edge 2 = (0,3)
    have hm : u (v 1) / u (v 2) ∈ rf u (v 0) (v 3) := hle (gen_mem u (v 1) (v 2))
    have hij : v 0 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_opp u T hT (v 0) (v 3) (v 2) (v 1) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 3, 2, 1] (by decide)]
    exact h0
  · -- edge 3 = (1,2) has its field inside edge 4 = (1,3)
    have hm : u (v 1) / u (v 2) ∈ rf u (v 1) (v 3) := hle (gen_mem u (v 1) (v 2))
    have hij : v 1 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 1) (v 3) (v 2) (v 0) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![1, 3, 2, 0] (by decide)]
    exact h0
  · -- edge 3 = (1,2) has its field inside edge 5 = (2,3)
    have hm : u (v 1) / u (v 2) ∈ rf u (v 2) (v 3) := hle (gen_mem u (v 1) (v 2))
    have hij : v 2 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_i u T hT (v 2) (v 3) (v 1) (v 0) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![2, 3, 1, 0] (by decide)]
    exact h0
  · -- edge 4 = (1,3) has its field inside edge 0 = (0,1)
    have hm : u (v 1) / u (v 3) ∈ rf u (v 0) (v 1) := hle (gen_mem u (v 1) (v 3))
    have hij : v 0 ≠ v 1 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 0) (v 1) (v 3) (v 2) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 1, 3, 2] (by decide)]
    exact h0
  · -- edge 4 = (1,3) has its field inside edge 1 = (0,2)
    have hm : u (v 1) / u (v 3) ∈ rf u (v 0) (v 2) := hle (gen_mem u (v 1) (v 3))
    have hij : v 0 ≠ v 2 := fun h => absurd (hv h) (by decide)
    have h0 := z_opp u T hT (v 0) (v 2) (v 3) (v 1) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 2, 3, 1] (by decide)]
    exact h0
  · -- edge 4 = (1,3) has its field inside edge 2 = (0,3)
    have hm : u (v 1) / u (v 3) ∈ rf u (v 0) (v 3) := hle (gen_mem u (v 1) (v 3))
    have hij : v 0 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 0) (v 3) (v 1) (v 2) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 3, 1, 2] (by decide)]
    exact h0
  · -- edge 4 = (1,3) has its field inside edge 3 = (1,2)
    have hm : u (v 1) / u (v 3) ∈ rf u (v 1) (v 2) := hle (gen_mem u (v 1) (v 3))
    have hij : v 1 ≠ v 2 := fun h => absurd (hv h) (by decide)
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/b9ccbf08171e/sp335/lean/FourForm4pq_check.lean · wm__gh_jkivilin_8cbfe149_2
    have h0 := z_adj_i u T hT (v 1) (v 2) (v 3) (v 0) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![1, 2, 3, 0] (by decide)]
    exact h0
  · -- edge 4 = (1,3) has its field inside edge 5 = (2,3)
    have hm : u (v 1) / u (v 3) ∈ rf u (v 2) (v 3) := hle (gen_mem u (v 1) (v 3))
    have hij : v 2 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 2) (v 3) (v 1) (v 0) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![2, 3, 1, 0] (by decide)]
    exact h0
  · -- edge 5 = (2,3) has its field inside edge 0 = (0,1)
    have hm : u (v 2) / u (v 3) ∈ rf u (v 0) (v 1) := hle (gen_mem u (v 2) (v 3))
    have hij : v 0 ≠ v 1 := fun h => absurd (hv h) (by decide)
    have h0 := z_opp u T hT (v 0) (v 1) (v 3) (v 2) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 1, 3, 2] (by decide)]
    exact h0
  · -- edge 5 = (2,3) has its field inside edge 1 = (0,2)
    have hm : u (v 2) / u (v 3) ∈ rf u (v 0) (v 2) := hle (gen_mem u (v 2) (v 3))
    have hij : v 0 ≠ v 2 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 0) (v 2) (v 3) (v 1) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 2, 3, 1] (by decide)]
    exact h0
  · -- edge 5 = (2,3) has its field inside edge 2 = (0,3)
    have hm : u (v 2) / u (v 3) ∈ rf u (v 0) (v 3) := hle (gen_mem u (v 2) (v 3))
    have hij : v 0 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 0) (v 3) (v 2) (v 1) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![0, 3, 2, 1] (by decide)]
    exact h0
  · -- edge 5 = (2,3) has its field inside edge 3 = (1,2)
    have hm : u (v 2) / u (v 3) ∈ rf u (v 1) (v 2) := hle (gen_mem u (v 2) (v 3))
    have hij : v 1 ≠ v 2 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 1) (v 2) (v 3) (v 0) hij (inv_gen_mem u hm)
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![1, 2, 3, 0] (by decide)]
    exact h0
  · -- edge 5 = (2,3) has its field inside edge 4 = (1,3)
    have hm : u (v 2) / u (v 3) ∈ rf u (v 1) (v 3) := hle (gen_mem u (v 2) (v 3))
    have hij : v 1 ≠ v 3 := fun h => absurd (hv h) (by decide)
    have h0 := z_adj_j u T hT (v 1) (v 3) (v 2) (v 0) hij hm
    rw [← perm_vec T ![u (v 0), u (v 1), u (v 2), u (v 3)] ![1, 3, 2, 0] (by decide)]
    exact h0

/-- Among any six divisors of `2pq` (p, q distinct odd primes) one divides another. -/
theorem width_two_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (d : Fin 6 → ℕ) (hd : ∀ e, d e ∣ 2 * p * q) : ∃ e e', e ≠ e' ∧ d e ∣ d e' := by
  let bits : ℕ → Bool × Bool × Bool := fun d => (decide (2 ∣ d), decide (p ∣ d), decide (q ∣ d))
  let g : Fin 6 → Fin 3 := fun e => chainIdx (bits (d e))
  obtain ⟨e, e', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have h0 : ∀ a, d a ≠ 0 := by
    intro a ha
    have h := hd a
    rw [ha, zero_dvd_iff] at h
    exact Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero hp.ne_zero) hq.ne_zero h
  have hdvd : ∀ a b : Fin 6, le3 (bits (d a)) (bits (d b)) → d a ∣ d b := by
    intro a b hab
    obtain ⟨h2, hP, hQ⟩ := hab
    simp only [bits, decide_eq_true_eq] at h2 hP hQ
    exact dvd_of_primes_dvd hp hq hp2 hq2 hpq (hd a) (h0 b) h2 hP hQ
  rcases chain_comparable _ _ heq with h | h
  · exact ⟨e, e', hne, hdvd e e' h⟩
  · exact ⟨e', e, hne.symm, hdvd e' e h⟩

/-- Card b9ccbf08171e: for `[K : F2] = 2pq` (p, q distinct odd primes), every binary basis `u` and
every alternating binary 4-form `T` such that each `T(u_i,u_j,-,-)` is balanced over
`F2(u_i/u_j)`, `T = 0`. -/
theorem fourform_vanish_2pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (hK : Module.finrank (ZMod 2) K = 2 * p * q)
    {ι : Type*} (u : Module.Basis ι (ZMod 2) K) (T : K [⋀^Fin 4]→ₗ[ZMod 2] ZMod 2)
    (hT : ∀ i j : ι, i ≠ j → ∀ c ∈ IntermediateField.adjoin (ZMod 2) {u i / u j},
      ∀ x y : K, T ![u i, u j, c * x, y] = T ![u i, u j, x, c * y]) :
    T = 0 :=
  fourform_vanish_of_width (fun d hd => width_two_mul p q hp hq hp2 hq2 hpq d (hK ▸ hd)) u T hT

end Main

end SP335

/-!
Side project 335, card 046772da76dd: the 4-form vanishes at degree `4pq`.

The divisor poset of `4pq` is covered by the four chains `{1, 2, 4, 4p, 4pq}`, `{p, 2p, 2pq}`,
`{q, 2q, 4q}`, `{pq}`, so six divisors put two in one chain (`width_four_mul`), and
`fourform_vanish_of_width` gives `T = 0`.
-/

namespace SP335

/-- A divisor of `4pq` divides `d'` as soon as each of `2, 4, p, q` dividing it divides `d'`. -/
theorem dvd_of_primes_dvd4 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) {d d' : ℕ} (hd : d ∣ 4 * p * q) (hd'0 : d' ≠ 0)
    (h2 : 2 ∣ d → 2 ∣ d') (h4 : 4 ∣ d → 4 ∣ d') (hP : p ∣ d → p ∣ d') (hQ : q ∣ d → q ∣ d') :
    d ∣ d' := by
  have h0 : 4 * p * q ≠ 0 := by
    have := hp.pos
    have := hq.pos
    positivity
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h0 (zero_dvd_iff.mp hd)
  rw [← Nat.factorization_le_iff_dvd hd0 hd'0]
  intro r
  have hle := (Nat.factorization_le_iff_dvd hd0 h0).mpr hd r
  have hfac : (4 * p * q).factorization r =
      (if 2 = r then 2 else 0) + (if p = r then 1 else 0) + (if q = r then 1 else 0) := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by norm_num) hp.ne_zero) hq.ne_zero,
      Nat.factorization_mul (by norm_num) hp.ne_zero, show (4 : ℕ) = 2 ^ 2 by norm_num,
      Nat.prime_two.factorization_pow, hp.factorization, hq.factorization]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  rw [hfac] at hle
  have one_le : ∀ {s : ℕ}, s.Prime → (s ∣ d → s ∣ d') →
      1 ≤ d.factorization s → 1 ≤ d'.factorization s := fun hs hsd h =>
    (hs.dvd_iff_one_le_factorization hd'0).mp (hsd ((hs.dvd_iff_one_le_factorization hd0).mpr h))
  by_cases hr2 : r = 2
  · subst hr2
    have h4' : 2 ^ 2 ∣ d → 2 ^ 2 ∣ d' := by norm_num; exact h4
    have a2 : 2 ≤ d.factorization 2 → 2 ≤ d'.factorization 2 := fun h =>
      (Nat.prime_two.pow_dvd_iff_le_factorization hd'0).mp
        (h4' ((Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr h))
    have a1 := one_le Nat.prime_two h2
    simp only [ite_true, hp2, hq2, ite_false] at hle
    rcases Nat.lt_or_ge (d.factorization 2) 1 with h | h
    · omega
    rcases Nat.lt_or_ge (d.factorization 2) 2 with h' | h'
    · have := a1 h
      omega
    · have := a2 h'
      omega
  by_cases hrp : r = p
  · subst hrp
    have a1 := one_le hp hP
    simp only [Ne.symm hr2, Ne.symm hpq, ite_true, ite_false] at hle
    rcases Nat.lt_or_ge (d.factorization r) 1 with h | h
    · omega
    · have := a1 h
      omega
  by_cases hrq : r = q
  · subst hrq
    have a1 := one_le hq hQ
    simp only [Ne.symm hr2, Ne.symm hrp, ite_true, ite_false] at hle
    rcases Nat.lt_or_ge (d.factorization r) 1 with h | h
    · omega
    · have := a1 h
      omega
  simp only [Ne.symm hr2, Ne.symm hrp, Ne.symm hrq, ite_false] at hle
  omega

/-- Chains covering the twelve divisors of `4pq` (bits: `2 | d`, `4 | d`, `p | d`, `q | d`):
`{1, 2, 4, 4p, 4pq}` (index 0), `{p, 2p, 2pq}` (1), `{q, 2q, 4q}` (2), `{pq}` (3). -/
def chainIdx4 : Bool × Bool × Bool × Bool → Fin 4
  | (false, _, true, true) => 3
  | (_, false, true, _) => 1
  | (_, _, false, true) => 2
  | _ => 0

def le4 (a b : Bool × Bool × Bool × Bool) : Prop :=
  (a.1 = true → b.1 = true) ∧ (a.2.1 = true → b.2.1 = true) ∧
    (a.2.2.1 = true → b.2.2.1 = true) ∧ (a.2.2.2 = true → b.2.2.2 = true)

instance (a b : Bool × Bool × Bool × Bool) : Decidable (le4 a b) := by
  unfold le4; infer_instance

/-- Bit vectors of actual divisors: `4 | d` implies `2 | d`. -/
def valid4 (a : Bool × Bool × Bool × Bool) : Prop := a.2.1 = true → a.1 = true

instance (a : Bool × Bool × Bool × Bool) : Decidable (valid4 a) := by
  unfold valid4; infer_instance

theorem chain_comparable4 : ∀ a b : Bool × Bool × Bool × Bool, valid4 a → valid4 b →
    chainIdx4 a = chainIdx4 b → le4 a b ∨ le4 b a := by
  decide

section FourPQMain

set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

/-- Among any six divisors of `4pq` (p, q distinct odd primes) one divides another. -/
theorem width_four_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (d : Fin 6 → ℕ) (hd : ∀ e, d e ∣ 4 * p * q) : ∃ e e', e ≠ e' ∧ d e ∣ d e' := by
  let bits : ℕ → Bool × Bool × Bool × Bool :=
    fun d => (decide (2 ∣ d), decide (4 ∣ d), decide (p ∣ d), decide (q ∣ d))
  let g : Fin 6 → Fin 4 := fun e => chainIdx4 (bits (d e))
  obtain ⟨e, e', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have h0 : ∀ a, d a ≠ 0 := by
    intro a ha
    have h := hd a
    rw [ha, zero_dvd_iff] at h
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) hp.ne_zero) hq.ne_zero h
  have hval : ∀ a, valid4 (bits (d a)) := by
    intro a
    simp only [valid4, bits, decide_eq_true_eq]
    exact dvd_trans (by norm_num)
  have hdvd : ∀ a b : Fin 6, le4 (bits (d a)) (bits (d b)) → d a ∣ d b := by
    intro a b hab
    obtain ⟨h2, h4, hP, hQ⟩ := hab
    simp only [bits, decide_eq_true_eq] at h2 h4 hP hQ
    exact dvd_of_primes_dvd4 hp hq hp2 hq2 hpq (hd a) (h0 b) h2 h4 hP hQ
  rcases chain_comparable4 _ _ (hval e) (hval e') heq with h | h
  · exact ⟨e, e', hne, hdvd e e' h⟩
  · exact ⟨e', e, hne.symm, hdvd e' e h⟩

/-- Card 046772da76dd: for `[K : F2] = 4pq` (p, q distinct odd primes), every binary basis `u` and
every alternating binary 4-form `T` such that each `T(u_i,u_j,-,-)` is balanced over
`F2(u_i/u_j)`, `T = 0`. -/
theorem fourform_vanish_4pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (hK : Module.finrank (ZMod 2) K = 4 * p * q)
    {ι : Type*} (u : Module.Basis ι (ZMod 2) K) (T : K [⋀^Fin 4]→ₗ[ZMod 2] ZMod 2)
    (hT : ∀ i j : ι, i ≠ j → ∀ c ∈ IntermediateField.adjoin (ZMod 2) {u i / u j},
      ∀ x y : K, T ![u i, u j, c * x, y] = T ![u i, u j, x, c * y]) :
    T = 0 :=
  fourform_vanish_of_width (fun d hd => width_four_mul p q hp hq hp2 hq2 hpq d (hK ▸ hd)) u T hT

/-- Every degree dividing `4pq` (e.g. `pq`, `2pq`, `4pq`, `2p`, `4p`). -/
theorem fourform_vanish_of_dvd_4pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (hK : Module.finrank (ZMod 2) K ∣ 4 * p * q)
    {ι : Type*} (u : Module.Basis ι (ZMod 2) K) (T : K [⋀^Fin 4]→ₗ[ZMod 2] ZMod 2)
    (hT : ∀ i j : ι, i ≠ j → ∀ c ∈ IntermediateField.adjoin (ZMod 2) {u i / u j},
      ∀ x y : K, T ![u i, u j, c * x, y] = T ![u i, u j, x, c * y]) :
    T = 0 :=
  fourform_vanish_of_width
    (fun d hd => width_four_mul p q hp hq hp2 hq2 hpq d (fun e => dvd_trans (hd e) hK)) u T hT

/-- Degrees `2^a p q` with `a ≤ 2`. -/
theorem fourform_vanish_two_pow_mul (a p q : ℕ) (ha : a ≤ 2) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hK : Module.finrank (ZMod 2) K = 2 ^ a * p * q)
    {ι : Type*} (u : Module.Basis ι (ZMod 2) K) (T : K [⋀^Fin 4]→ₗ[ZMod 2] ZMod 2)
    (hT : ∀ i j : ι, i ≠ j → ∀ c ∈ IntermediateField.adjoin (ZMod 2) {u i / u j},
      ∀ x y : K, T ![u i, u j, c * x, y] = T ![u i, u j, x, c * y]) :
    T = 0 := by
  refine fourform_vanish_of_dvd_4pq p q hp hq hp2 hq2 hpq ?_ u T hT
  rw [hK, show (4 : ℕ) = 2 ^ 2 by norm_num]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 ha) p) q

/-- A divisor of `r^a p q` divides `d'` as soon as its `r`-exponent is at most that of `d'` and each
of `p, q` dividing it divides `d'`. -/
theorem dvd_of_pow_mul_dvd {r p q a : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (hrp : r ≠ p) (hrq : r ≠ q) (hpq : p ≠ q) {d d' : ℕ} (hd : d ∣ r ^ a * p * q) (hd'0 : d' ≠ 0)
    (hR : d.factorization r ≤ d'.factorization r) (hP : p ∣ d → p ∣ d') (hQ : q ∣ d → q ∣ d') :
    d ∣ d' := by
  have h0 : r ^ a * p * q ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (pow_ne_zero a hr.ne_zero) hp.ne_zero) hq.ne_zero
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h0 (zero_dvd_iff.mp hd)
  rw [← Nat.factorization_le_iff_dvd hd0 hd'0]
  intro s
  have hle := (Nat.factorization_le_iff_dvd hd0 h0).mpr hd s
  have hfac : (r ^ a * p * q).factorization s =
      (if r = s then a else 0) + (if p = s then 1 else 0) + (if q = s then 1 else 0) := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero a hr.ne_zero) hp.ne_zero) hq.ne_zero,
      Nat.factorization_mul (pow_ne_zero a hr.ne_zero) hp.ne_zero, hr.factorization_pow,
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/b9ccbf08171e/sp335/lean/FourForm4pq_check.lean · wm__gh_jkivilin_8cbfe149_3
      hp.factorization, hq.factorization]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  rw [hfac] at hle
  have one_le : ∀ {t : ℕ}, t.Prime → (t ∣ d → t ∣ d') →
      1 ≤ d.factorization t → 1 ≤ d'.factorization t := fun ht htd h =>
    (ht.dvd_iff_one_le_factorization hd'0).mp (htd ((ht.dvd_iff_one_le_factorization hd0).mpr h))
  by_cases hsr : s = r
  · subst hsr
    exact hR
  by_cases hsp : s = p
  · subst hsp
    have a1 := one_le hp hP
    simp only [hrp, Ne.symm hpq, ite_true, ite_false] at hle
    rcases Nat.lt_or_ge (d.factorization s) 1 with h | h
    · omega
    · have := a1 h
      omega
  by_cases hsq : s = q
  · subst hsq
    have a1 := one_le hq hQ
    simp only [hrq, hpq, ite_true, ite_false] at hle
    rcases Nat.lt_or_ge (d.factorization s) 1 with h | h
    · omega
    · have := a1 h
      omega
  simp only [Ne.symm hsr, Ne.symm hsp, Ne.symm hsq, ite_false] at hle
  omega

/-- Among any six divisors of `r^a p q` (r, p, q distinct primes, any `a`) one divides another:
two of them agree on divisibility by `p` and by `q`, and the one with the smaller `r`-exponent
divides the other. -/
theorem width_pow_mul (r p q a : ℕ) (hr : r.Prime) (hp : p.Prime) (hq : q.Prime) (hrp : r ≠ p)
    (hrq : r ≠ q) (hpq : p ≠ q) (d : Fin 6 → ℕ) (hd : ∀ e, d e ∣ r ^ a * p * q) :
    ∃ e e', e ≠ e' ∧ d e ∣ d e' := by
  let g : Fin 6 → Bool × Bool := fun e => (decide (p ∣ d e), decide (q ∣ d e))
  obtain ⟨e, e', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have h0 : ∀ b, d b ≠ 0 := by
    intro b hb
    have h := hd b
    rw [hb, zero_dvd_iff] at h
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (pow_ne_zero a hr.ne_zero) hp.ne_zero) hq.ne_zero h
  have hP : p ∣ d e ↔ p ∣ d e' := by
    have := congrArg Prod.fst heq
    simpa [g] using this
  have hQ : q ∣ d e ↔ q ∣ d e' := by
    have := congrArg Prod.snd heq
    simpa [g] using this
  rcases le_total ((d e).factorization r) ((d e').factorization r) with h | h
  · exact ⟨e, e', hne, dvd_of_pow_mul_dvd hr hp hq hrp hrq hpq (hd e) (h0 e') h hP.mp hQ.mp⟩
  · exact ⟨e', e, hne.symm,
      dvd_of_pow_mul_dvd hr hp hq hrp hrq hpq (hd e') (h0 e) h hP.mpr hQ.mpr⟩

/-- Every degree dividing `r^a p q` (r, p, q distinct primes, any `a`), e.g. `2^a p q`. -/
theorem fourform_vanish_of_dvd_pow_mul (r p q a : ℕ) (hr : r.Prime) (hp : p.Prime)
    (hq : q.Prime) (hrp : r ≠ p) (hrq : r ≠ q) (hpq : p ≠ q)
    (hK : Module.finrank (ZMod 2) K ∣ r ^ a * p * q)
    {ι : Type*} (u : Module.Basis ι (ZMod 2) K) (T : K [⋀^Fin 4]→ₗ[ZMod 2] ZMod 2)
    (hT : ∀ i j : ι, i ≠ j → ∀ c ∈ IntermediateField.adjoin (ZMod 2) {u i / u j},
      ∀ x y : K, T ![u i, u j, c * x, y] = T ![u i, u j, x, c * y]) :
    T = 0 :=
  fourform_vanish_of_width
    (fun d hd => width_pow_mul r p q a hr hp hq hrp hrq hpq d (fun e => dvd_trans (hd e) hK)) u T hT

end FourPQMain

end SP335

#print axioms SP335.width_four_mul
#print axioms SP335.fourform_vanish_4pq
#print axioms SP335.fourform_vanish_of_width
#print axioms SP335.fourform_vanish_of_dvd_4pq
#print axioms SP335.fourform_vanish_two_pow_mul
#print axioms SP335.width_pow_mul
#print axioms SP335.fourform_vanish_of_dvd_pow_mul

-- End of nexp-cards/rungs/b9ccbf08171e/sp335/lean/FourForm4pq_check.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_8cbfe149
