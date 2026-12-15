import Mathlib

/-!
# Hamming balls and scrambled product graphs, part 1: the construction
-/

namespace SP317

/-- Hamming weight. -/
def wt {n : ℕ} (u : Fin n → ZMod 2) : ℕ := (Finset.univ.filter fun i : Fin n => u i ≠ 0).card

theorem add_self' {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (v i)

theorem cancel4 {n : ℕ} (c a b : Fin n → ZMod 2) : c + a + b + a + b = c := by
  rw [show c + a + b + a + b = c + (a + a) + (b + b) by abel, add_self', add_self', add_zero, add_zero]

/-- The scrambling map `(a, b, c) ↦ (a, b, M⁻¹ c + a + b)`. -/
def scr {n : ℕ} (M : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  toFun p := (p.1, p.2.1, M.symm p.2.2 + p.1 + p.2.1)
  invFun q := (q.1, q.2.1, M (q.2.2 + q.1 + q.2.1))
  map_add' p q := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]
  left_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show M (M.symm p.2.2 + p.1 + p.2.1 + p.1 + p.2.1) = p.2.2
    rw [cancel4, LinearEquiv.apply_symm_apply]
  right_inv q := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show M.symm (M (q.2.2 + q.1 + q.2.1)) + q.1 + q.2.1 = q.2.2
    rw [LinearEquiv.symm_apply_apply, cancel4]

theorem bit_or : ∀ x y : ZMod 2, x + y + x * y = 0 → x = 0 ∧ y = 0 := by decide
theorem bit_or' : ∀ x y : ZMod 2, x + y + x * y ≠ 0 → x ≠ 0 ∨ y ≠ 0 := by decide

/-- **The construction.** If `wt b + wt (M b) > w` for all `b ≠ 0`, the scrambled graph misses the ball of
radius `w` off zero. -/
theorem key {n : ℕ} (w : ℕ) (M : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (hM : ∀ b : Fin n → ZMod 2, b ≠ 0 → w < wt b + wt (M b))
    (p : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2)) (hp : p ≠ 0)
    (hw : wt p.1 + wt p.2.1 + wt p.2.2 ≤ w) : ¬ (scr M p).2.2 = (scr M p).1 * (scr M p).2.1 := by
  intro hG
  obtain ⟨a, b, c⟩ := p
  have hG' : M.symm c + a + b = a * b := hG
  have hc : c = M (a + b + a * b) := by
    have : M.symm c = a + b + a * b := by
      have h : M.symm c + a + b + a + b = a * b + a + b := by rw [hG']
      rw [cancel4] at h
      rw [h]; abel
    rw [← this, LinearEquiv.apply_symm_apply]
  have hu : a + b + a * b ≠ 0 := by
    intro h0
    have hab : ∀ i, a i = 0 ∧ b i = 0 := fun i => bit_or (a i) (b i) (by
      have := congrFun h0 i
      simpa using this)
    have ha : a = 0 := funext fun i => (hab i).1
    have hb : b = 0 := funext fun i => (hab i).2
    apply hp
    rw [hc, ha, hb]
    simp
  have hwt : wt (a + b + a * b) ≤ wt a + wt b := by
    unfold wt
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases bit_or' (a i) (b i) (by simpa using hi.2) with h | h
    · exact Or.inl ⟨Finset.mem_univ _, h⟩
    · exact Or.inr ⟨Finset.mem_univ _, h⟩
  have h1 := hM _ hu
  rw [← hc] at h1
  have hw' : wt a + wt b + wt c ≤ w := hw
  omega

/-- `J - I` on four bits. -/
def f4 : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun b := fun i => (b 0 + b 1 + b 2 + b 3) + b i
  map_add' b c := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' a b := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem f4_inv : Function.Involutive f4 := by
  intro b
  funext i
  show (f4 b 0 + f4 b 1 + f4 b 2 + f4 b 3) + f4 b i = b i
  show ((b 0 + b 1 + b 2 + b 3) + b 0 + ((b 0 + b 1 + b 2 + b 3) + b 1) + ((b 0 + b 1 + b 2 + b 3) + b 2) +
    ((b 0 + b 1 + b 2 + b 3) + b 3)) + ((b 0 + b 1 + b 2 + b 3) + b i) = b i
  have h : ∀ x0 x1 x2 x3 y : ZMod 2, ((x0 + x1 + x2 + x3) + x0 + ((x0 + x1 + x2 + x3) + x1) +
      ((x0 + x1 + x2 + x3) + x2) + ((x0 + x1 + x2 + x3) + x3)) + ((x0 + x1 + x2 + x3) + y) = y := by decide
  exact h _ _ _ _ _

set_option maxRecDepth 100000 in
theorem f4_wt : ∀ b : Fin 4 → ZMod 2, b ≠ 0 → 3 < wt b + wt (f4 b) := by decide +kernel

theorem four : ∃ A : ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ≃ₗ[ZMod 2]
    ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)),
    ∀ p, p ≠ 0 → wt p.1 + wt p.2.1 + wt p.2.2 ≤ 3 → ¬ (A p).2.2 = (A p).1 * (A p).2.1 :=
  ⟨scr (LinearEquiv.ofInvolutive f4 f4_inv), fun p hp hw =>
    key 3 (LinearEquiv.ofInvolutive f4 f4_inv) (fun b hb => f4_wt b hb) p hp hw⟩

end SP317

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

/-!
# Hamming balls fail as off-origin samplers (card f071dc907e70)
-/

open SP317 in
theorem X : ∀ n w : ℕ, 1 ≤ n → let F := ZMod 2; let B := Fin n → F; let V := B × B × B; let wt (u : B) := (Finset.univ.filter fun i : Fin n => u i ≠ 0).card; let wv (p : V) := wt p.1 + wt p.2.1 + wt p.2.2; let inG (p : V) := p.2.2 = p.1 * p.2.1; ((∀ M : B ≃ₗ[F] B, (∀ b : B, b ≠ 0 → w < wt b + wt (M b)) → ∃ A : V ≃ₗ[F] V, ∀ p : V, p ≠ 0 → wv p ≤ w → ¬ inG (A p)) ∧ ((∑ r ∈ Finset.Icc 2 w, (2 * n).choose r) < 2 ^ n - 1 → ∃ A : V ≃ₗ[F] V, ∀ p : V, p ≠ 0 → wv p ≤ w → ¬ inG (A p))) ∧ (n = 4 → w = 3 → ∃ A : V ≃ₗ[F] V, ∀ p : V, p ≠ 0 → wv p ≤ 3 → ¬ inG (A p)) := by
  intro n w hn F B V wt' wv inG
  refine ⟨⟨fun M hM => ⟨scr M, fun p hp hw => key w M hM p hp hw⟩, fun hc => ?_⟩, fun h4 h3 => ?_⟩
  · obtain ⟨M, hM⟩ := exists_M n w hn hc
    exact ⟨scr M, fun p hp hw => key w M hM p hp hw⟩
  · subst h4
    subst h3
    exact four
