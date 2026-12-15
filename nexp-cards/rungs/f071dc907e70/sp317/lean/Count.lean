import SP317.Key

/-!
# Hamming balls and scrambled product graphs, part 2: a good `M` exists by counting

The multiplications by the units of `GF(2^n)`, carried to `Fin n → ZMod 2`, are `2^n - 1` linear equivalences,
and for `b ≠ 0` the value `M b` determines the multiplier. So the multipliers that are bad inject into the
pairs `(b, c)` of total weight between 2 and `w`, of which there are at most `∑ C(2n, r)`.
-/

namespace SP317

open Finset

theorem wt_pos {n : ℕ} (b : Fin n → ZMod 2) (hb : b ≠ 0) : 1 ≤ wt b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

theorem bit_eq : ∀ x y : ZMod 2, (x ≠ 0 ↔ y ≠ 0) → x = y := by decide

/-- The support of a pair as a subset of `Fin n ⊕ Fin n`. -/
def supp2 {n : ℕ} (pc : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Finset (Fin n ⊕ Fin n) :=
  (Finset.univ.filter fun i : Fin n => pc.1 i ≠ 0).disjSum (Finset.univ.filter fun i : Fin n => pc.2 i ≠ 0)

theorem supp2_inj {n : ℕ} : Function.Injective (supp2 (n := n)) := by
  intro p q h
  refine Prod.ext (funext fun i => bit_eq _ _ ?_) (funext fun i => bit_eq _ _ ?_)
  · have := congrArg (fun s => Sum.inl i ∈ s) h
    simpa [supp2] using this
  · have := congrArg (fun s => Sum.inr i ∈ s) h
    simpa [supp2] using this

theorem supp2_card {n : ℕ} (pc : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : (supp2 pc).card = wt pc.1 + wt pc.2 := by
  unfold supp2 wt
  rw [Finset.card_disjSum]

/-- Pairs of total weight `r` number at most `C(2n, r)`. -/
theorem pairs_le {n : ℕ} (r : ℕ) :
    (Finset.univ.filter fun pc : (Fin n → ZMod 2) × (Fin n → ZMod 2) => wt pc.1 + wt pc.2 = r).card ≤
      (2 * n).choose r := by
  have h : (Finset.powersetCard r (Finset.univ : Finset (Fin n ⊕ Fin n))).card = (2 * n).choose r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]
  rw [← h]
  refine Finset.card_le_card_of_injOn supp2 ?_ (fun p _ q _ hpq => supp2_inj hpq)
  intro pc hpc
  have hpc' := (Finset.mem_filter.mp hpc).2
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [supp2_card, hpc']⟩

theorem pairs_range_le {n : ℕ} (w : ℕ) :
    (Finset.univ.filter fun pc : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
      2 ≤ wt pc.1 + wt pc.2 ∧ wt pc.1 + wt pc.2 ≤ w).card ≤ ∑ r ∈ Finset.Icc 2 w, (2 * n).choose r := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun pc : (Fin n → ZMod 2) × (Fin n → ZMod 2) => wt pc.1 + wt pc.2)
    (t := Finset.Icc 2 w) (fun pc hpc => Finset.mem_Icc.mpr (Finset.mem_filter.mp hpc).2)]
  refine Finset.sum_le_sum fun r _ => ?_
  refine (Finset.card_le_card ?_).trans (pairs_le r)
  intro pc hpc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpc).2⟩

open Classical in
/-- **A good `M` exists.** -/
theorem exists_M (n w : ℕ) (hn : 1 ≤ n) (hcount : (∑ r ∈ Finset.Icc 2 w, (2 * n).choose r) < 2 ^ n - 1) :
    ∃ M : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2), ∀ b : Fin n → ZMod 2, b ≠ 0 → w < wt b + wt (M b) := by
  have hn0 : n ≠ 0 := by omega
  let K := GaloisField 2 n
  have hfr : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
    rw [GaloisField.finrank 2 hn0, Module.finrank_fin_fun]
  let e : K ≃ₗ[ZMod 2] (Fin n → ZMod 2) := LinearEquiv.ofFinrankEq K (Fin n → ZMod 2) hfr
  haveI : Fintype K := Fintype.ofEquiv _ e.symm.toEquiv
  have hcardK : Fintype.card K = 2 ^ n := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcardU : Fintype.card Kˣ = 2 ^ n - 1 := by rw [Fintype.card_units, hcardK]
  -- multiplication by a unit as a linear equivalence of `K`
  let mulE : Kˣ → (K ≃ₗ[ZMod 2] K) := fun α =>
    LinearEquiv.ofLinear (LinearMap.mulLeft (ZMod 2) (α : K)) (LinearMap.mulLeft (ZMod 2) ((α⁻¹ : Kˣ) : K))
      (by ext x; simp [← mul_assoc]) (by ext x; simp [← mul_assoc])
  let Mα : Kˣ → ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) := fun α => (e.symm.trans (mulE α)).trans e
  have hMα : ∀ (α : Kˣ) (b : Fin n → ZMod 2), Mα α b = e ((α : K) * e.symm b) := fun α b => rfl
  by_contra hall
  push Not at hall
  have hbad : ∀ α : Kˣ, ∃ b : Fin n → ZMod 2, b ≠ 0 ∧ wt b + wt (Mα α b) ≤ w := fun α => hall (Mα α)
  choose bs hbs0 hbsw using hbad
  let g : Kˣ → (Fin n → ZMod 2) × (Fin n → ZMod 2) := fun α => (bs α, Mα α (bs α))
  have hginj : Function.Injective g := by
    intro α β h
    have h1 : bs α = bs β := congrArg Prod.fst h
    have h2 : Mα α (bs α) = Mα β (bs β) := congrArg Prod.snd h
    rw [hMα, hMα, ← h1] at h2
    have h3 : (α : K) * e.symm (bs α) = (β : K) * e.symm (bs α) := e.injective h2
    have hx : e.symm (bs α) ≠ 0 := fun h0 => hbs0 α (by
      have := congrArg e h0
      simpa using this)
    exact Units.ext (mul_right_cancel₀ hx h3)
  have hle : Fintype.card Kˣ ≤ (Finset.univ.filter fun pc : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
      2 ≤ wt pc.1 + wt pc.2 ∧ wt pc.1 + wt pc.2 ≤ w).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn g ?_ (fun a _ b _ hab => hginj hab)
    intro α _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hbsw α⟩
    have h1 := wt_pos (bs α) (hbs0 α)
    have h2 : Mα α (bs α) ≠ 0 := fun h0 => hbs0 α (by
      have := congrArg (Mα α).symm h0
      simpa using this)
    have h3 := wt_pos _ h2
    show 2 ≤ wt (bs α) + wt (Mα α (bs α))
    omega
  have := hle.trans (pairs_range_le (n := n) w)
  omega

end SP317

#print axioms SP317.exists_M
