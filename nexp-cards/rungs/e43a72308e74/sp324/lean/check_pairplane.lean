import Mathlib

/-
  nexp-cards/rungs/e43a72308e74/sp324/lean/check_pairplane.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_ba121c45.
-/

/-!
# 324: the pair-plane chain of 321 (L1, L2, L3, L5 without chains, L6, L8, L9, subset-sum form)

`K` is a finite field and `e : K ≃+ (Fin n → ZMod 2)` gives coordinates (in the application: the
coordinates in an `F2`-basis `b_k = e.symm (Pi.single k 1)`); nothing else about `e` is used.
`wt x` is the weight of `e x`, `Disj x y` says that `e x` and `e y` have disjoint supports, and
* `R t = ∑_x [Disj x (t x)] 2^(-wt x - wt (t x))`, `L t = #{x : Disj x (t x)}`,
* `Q c = ∑_(x, y ≠ 0) [Disj x y ∧ Disj (c x) (c y)] 2^(-wt x - wt y - wt (c x) - wt (c y))`,
* `R_le w t`: the part of `R t` from the `x` with `wt x + wt (t x) ≤ w`.

Main results: `A1` (sum rule, `R 0`, `R 1`), `A2` (unweighted sum rule), `A3` (subset-sum form),
`A4` (second moment over `t ≠ 0` and `Q 1`), `A5` (pair plane count `= 2^n R t`), `A6` (unit columns
without chains: `R t ≥ (5/4)^|U|`), `A7` (`∑_(t ≠ 0, 1) #unit columns = n (n - 1)`), `A8` (Markov),
`A9` (low-weight part).

Part B (C2 for a fixed basis): `sum_sq_sub_one` (`∑_(t ≠ 0) (R t - 1)^2 = ∑_(c ≠ 0) Q c`),
`R_le_five_fourths` (`R t ≤ (5/4)^n` for `t ≠ 0`), `R_sform` (`R t = ∑_s 2^(-wt s) [supp((1 + t)⁻¹ s) ⊆ supp s]`),
`B3` with `card_Slow_le` (the multipliers carrying a disjoint pair of weight `≤ w` contribute at most
`|S_w| (5/4)^(2n)`, and `|S_w| 2^(-w)` is at most the right side of `A9`).

Optional (L5 with chains): `L5_chain` (`R t ≥ (6/5)^|U|` for `t ≠ 1` with unit columns on `U`), via `R_ge_Zi`
(`R t` is at least the independence polynomial `Zi σ U` at `1/4` of the graph with edges `{k, σ k}`) and `Zi_bound`
(`Zi σ V ≥ (6/5)^|V|` for injective fixed-point-free `σ`, by induction on `|V|`).

Method: the weight of a pair is a product over coordinates, `W z u v = ∏_i cw z (u_i) (v_i)` with
`cw z` equal to `1, z, z, 0` on the bit pairs `00, 01, 10, 11`; sums over `F2^n` of such products
factor (`Fintype.prod_sum`), and `t ↦ t x` is a bijection for `x ≠ 0` (`sum_t_all`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace SP324

section Vec

variable {n : ℕ}

def vwt (u : Fin n → ZMod 2) : ℕ := (univ.filter fun i => u i ≠ 0).card

def cw {M : Type*} [CommRing M] (z : M) (a b : ZMod 2) : M :=
  (if a = 0 then 1 else z) * (if b = 0 then 1 else z) * (if a * b = 0 then 1 else 0)

def W {M : Type*} [CommRing M] (z : M) (u v : Fin n → ZMod 2) : M := ∏ i, cw z (u i) (v i)

theorem W_eq {M : Type*} [CommRing M] (z : M) (u v : Fin n → ZMod 2) :
    W z u v = if (∀ i, u i * v i = 0) then z ^ (vwt u + vwt v) else 0 := by
  simp only [W, cw, prod_mul_distrib]
  rw [prod_boole]
  simp only [prod_ite, prod_const_one, prod_const, one_mul, mem_univ, true_implies]
  split_ifs <;> simp [vwt, pow_add]

theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ b, f b = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem sum_cw_right {M : Type*} [CommRing M] (z : M) (a : ZMod 2) :
    ∑ b, cw z a b = if a = 0 then 1 + z else z := by
  rw [sum_zmod2]
  rcases zmod2_cases a with rfl | rfl <;> simp [cw]

theorem sum_cw_left {M : Type*} [CommRing M] (z : M) :
    ∑ a, cw z a 0 = 1 + z := by
  rw [sum_zmod2]; simp [cw]

theorem sum_prod_vec {M : Type*} [CommRing M] (h : Fin n → ZMod 2 → M) :
    ∑ v : Fin n → ZMod 2, ∏ i, h i (v i) = ∏ i, ∑ b, h i b := (Fintype.prod_sum h).symm

theorem sum_W_right {M : Type*} [CommRing M] (z : M) (u : Fin n → ZMod 2) :
    ∑ v, W z u v = ∏ i, (if u i = 0 then 1 + z else z) := by
  simp only [W]
  rw [sum_prod_vec (fun i b => cw z (u i) b)]
  simp [sum_cw_right]

theorem sum_sum_W {M : Type*} [CommRing M] (z : M) :
    ∑ u : Fin n → ZMod 2, ∑ v, W z u v = (1 + 2 * z) ^ n := by
  simp only [sum_W_right]
  rw [sum_prod_vec (fun _ b => if b = 0 then 1 + z else z), sum_zmod2]
  simp; ring

theorem sum_W_zero_left {M : Type*} [CommRing M] (z : M) :
    ∑ v : Fin n → ZMod 2, W z 0 v = (1 + z) ^ n := by
  rw [sum_W_right]; simp

theorem sum_W_zero_right {M : Type*} [CommRing M] (z : M) :
    ∑ u : Fin n → ZMod 2, W z u 0 = (1 + z) ^ n := by
  simp only [W, Pi.zero_apply]
  rw [sum_prod_vec (fun _ a => cw z a 0)]
  simp [sum_cw_left]

theorem W_zero_zero {M : Type*} [CommRing M] (z : M) : W z (0 : Fin n → ZMod 2) 0 = 1 := by
  simp [W, cw]

end Vec

/-! ### Independence polynomial of a graph of maximum degree 2 (for L5 with chains) -/

section Chain

variable {n : ℕ} (σ : Fin n → Fin n)

/-- `I` contains no edge `{k, σ k}`. -/
def Indep (I : Finset (Fin n)) : Prop := ∀ k ∈ I, σ k ∉ I

instance instDecidableIndep (I : Finset (Fin n)) : Decidable (Indep σ I) :=
  inferInstanceAs (Decidable (∀ k ∈ I, σ k ∉ I))

/-- Independence polynomial at `1/4` of the graph on `V` with edges `{k, σ k}`. -/
def Zi (V : Finset (Fin n)) : ℚ := ∑ I ∈ V.powerset.filter (Indep σ), (1/4 : ℚ) ^ I.card

/-- `k`, `σ k` and the `σ`-preimages of `k` in `V`. -/
def Nb (V : Finset (Fin n)) (k : Fin n) : Finset (Fin n) :=
  insert k (insert (σ k) (V.filter (fun m => σ m = k)))

theorem Zi_empty : Zi σ ∅ = 1 := by
  unfold Zi
  rw [powerset_empty, filter_singleton]
  simp [Indep]

omit σ in
theorem subset_erase_iff' {s t : Finset (Fin n)} {a : Fin n} : s ⊆ t.erase a ↔ s ⊆ t ∧ a ∉ s := by
  constructor
  · intro h
    exact ⟨h.trans (erase_subset _ _), fun ha => (notMem_erase a t) (h ha)⟩
  · rintro ⟨h1, h2⟩ x hx
    exact mem_erase.2 ⟨fun h => h2 (h ▸ hx), h1 hx⟩

theorem Zi_rec (V : Finset (Fin n)) (k : Fin n) (hk : k ∈ V) (hkk : σ k ≠ k) :
    Zi σ V = Zi σ (V.erase k) + (1/4) * Zi σ (V \ Nb σ V k) := by
  unfold Zi
  rw [← sum_filter_add_sum_filter_not _ (fun I => k ∈ I), add_comm]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext I
    simp only [mem_filter, mem_powerset, subset_erase_iff']
    tauto
  · rw [mul_sum]
    refine sum_nbij' (fun I => I.erase k) (fun J => insert k J) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      simp only [mem_filter, mem_powerset] at hI ⊢
      obtain ⟨⟨hIV, hind⟩, hkI⟩ := hI
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · rw [mem_erase] at hm
        rw [mem_sdiff]
        refine ⟨hIV hm.2, ?_⟩
        simp only [Nb, mem_insert, mem_filter, not_or, not_and]
        refine ⟨hm.1, ?_, fun _ hσm => ?_⟩
        · rintro rfl
          exact hind k hkI hm.2
        · exact hind m hm.2 (hσm ▸ hkI)
      · rw [mem_erase] at hm ⊢
        exact fun h => hind m hm.2 h.2
    · intro J hJ
      simp only [mem_filter, mem_powerset] at hJ ⊢
      obtain ⟨hJV, hind⟩ := hJ
      have hJN : ∀ m ∈ J, m ∉ Nb σ V k := fun m hm => (mem_sdiff.1 (hJV hm)).2
      refine ⟨⟨?_, ?_⟩, mem_insert_self _ _⟩
      · intro m hm
        rw [mem_insert] at hm
        rcases hm with rfl | hm
        · exact hk
        · exact (mem_sdiff.1 (hJV hm)).1
      · intro m hm hσm
        rw [mem_insert] at hm hσm
        rcases hm with rfl | hm
        · rcases hσm with h | h
          · exact hkk h
          · exact hJN _ h (by simp [Nb])
        · rcases hσm with h | h
          · exact hJN m hm (by simp [Nb, h, (mem_sdiff.1 (hJV hm)).1])
          · exact hind m hm h
    · intro I hI
      simp only [mem_filter] at hI
      exact insert_erase hI.2
    · intro J hJ
      simp only [mem_filter, mem_powerset] at hJ
      have : k ∉ J := fun h => (mem_sdiff.1 (hJ.1 h)).2 (by simp [Nb])
      exact erase_insert this
    · intro I hI
      simp only [mem_filter] at hI
      rw [← card_erase_add_one hI.2, pow_succ, mul_comm]

theorem card_filter_preimage_le (V : Finset (Fin n)) (hinj : Set.InjOn σ V) (k : Fin n) :
    (V.filter (fun m => σ m = k)).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  rw [mem_filter] at ha hb
  exact hinj ha.1 hb.1 (ha.2.trans hb.2.symm)

theorem card_inter_Nb_le (V : Finset (Fin n)) (hinj : Set.InjOn σ V) (k : Fin n) :
    (V ∩ Nb σ V k).card ≤ 3 := by
  calc (V ∩ Nb σ V k).card ≤ (Nb σ V k).card := card_le_card inter_subset_right
    _ ≤ (insert (σ k) (V.filter (fun m => σ m = k))).card + 1 := card_insert_le _ _
    _ ≤ (V.filter (fun m => σ m = k)).card + 1 + 1 := by
        have := card_insert_le (σ k) (V.filter (fun m => σ m = k)); omega
    _ ≤ 3 := by have := card_filter_preimage_le σ V hinj k; omega

theorem card_sdiff_Nb (V : Finset (Fin n)) (k : Fin n) :
    (V \ Nb σ V k).card + (V ∩ Nb σ V k).card = V.card :=
  card_sdiff_add_card_inter V (Nb σ V k)

/-- The neighbour `σ k` of `k` has at most one other neighbour after `k` is removed. -/
theorem small_after_erase_image (V : Finset (Fin n)) (hinj : Set.InjOn σ V) (k : Fin n) (hk : k ∈ V) :
    ((V.erase k) ∩ Nb σ (V.erase k) (σ k)).card ≤ 2 := by
  have hf : (V.erase k).filter (fun m => σ m = σ k) = ∅ := by
    ext m
    simp only [mem_filter, mem_erase, notMem_empty, iff_false, not_and]
    intro hmk hσ
    exact hmk.1 (hinj hmk.2 hk hσ)
  calc ((V.erase k) ∩ Nb σ (V.erase k) (σ k)).card ≤ (Nb σ (V.erase k) (σ k)).card :=
        card_le_card inter_subset_right
    _ ≤ 2 := by
        simp only [Nb, hf, insert_empty]
        exact (card_insert_le _ _).trans (by simp)

/-- A preimage `m` of `k` has at most one other neighbour after `k` is removed. -/
theorem small_after_erase_preimage (V : Finset (Fin n)) (hinj : Set.InjOn σ V) (k m : Fin n)
    (hσm : σ m = k) :
    ((V.erase k) ∩ Nb σ (V.erase k) m).card ≤ 2 := by
  have hsub : (V.erase k) ∩ Nb σ (V.erase k) m ⊆ insert m ((V.erase k).filter (fun m' => σ m' = m)) := by
    intro a ha
    rw [mem_inter] at ha
    simp only [Nb, mem_insert] at ha
    rcases ha.2 with h | h | h
    · rw [h]; exact mem_insert_self _ _
    · exfalso; rw [h, hσm] at ha; exact (notMem_erase k V) ha.1
    · exact mem_insert_of_mem h
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((V.erase k).filter (fun m' => σ m' = m)).card + 1 := card_insert_le _ _
    _ ≤ 2 := by
        have := card_filter_preimage_le σ (V.erase k)
          (hinj.mono fun x hx => mem_of_mem_erase (mem_coe.1 hx)) m
        omega

theorem Zi_bound : ∀ N : ℕ, ∀ V : Finset (Fin n), V.card = N → Set.InjOn σ V → (∀ k ∈ V, σ k ≠ k) →
    (6/5 : ℚ) ^ N ≤ Zi σ V ∧
      ((∃ k ∈ V, (V ∩ Nb σ V k).card ≤ 2) → (26/25 : ℚ) * (6/5) ^ N ≤ Zi σ V) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V hV hinj hfix
  -- the bound for a vertex with at most one neighbour
  have hsmall : (∃ k ∈ V, (V ∩ Nb σ V k).card ≤ 2) → (26/25 : ℚ) * (6/5) ^ N ≤ Zi σ V := by
    rintro ⟨k, hk, hk2⟩
    have hrec := Zi_rec σ V k hk (hfix k hk)
    have hkN : k ∈ V ∩ Nb σ V k := mem_inter.2 ⟨hk, by simp [Nb]⟩
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/e43a72308e74/sp324/lean/check_pairplane.lean · wm__gh_jkivilin_ba121c45_1
    have hpos : 1 ≤ (V ∩ Nb σ V k).card := card_pos.2 ⟨k, hkN⟩
    have hsd := card_sdiff_Nb σ V k
    have hVe : (V.erase k).card = N - 1 := by rw [card_erase_of_mem hk, hV]
    have hN1 : 1 ≤ N := by rw [← hV]; exact card_pos.2 ⟨k, hk⟩
    have hinjE : Set.InjOn σ ((V.erase k : Finset (Fin n)) : Set (Fin n)) :=
      hinj.mono fun x hx => mem_of_mem_erase (mem_coe.1 hx)
    have hfixE : ∀ m ∈ V.erase k, σ m ≠ m := fun m hm => hfix m (mem_of_mem_erase hm)
    have hinjS : Set.InjOn σ ((V \ Nb σ V k : Finset (Fin n)) : Set (Fin n)) :=
      hinj.mono fun x hx => (mem_sdiff.1 (mem_coe.1 hx)).1
    have hfixS : ∀ m ∈ V \ Nb σ V k, σ m ≠ m := fun m hm => hfix m (mem_sdiff.1 hm).1
    rcases Nat.lt_or_ge (V ∩ Nb σ V k).card 2 with h1 | h2
    · -- isolated vertex: `V \ Nb = V.erase k`
      have hcard1 : (V ∩ Nb σ V k).card = 1 := by omega
      have heq : V \ Nb σ V k = V.erase k := by
        apply eq_of_subset_of_card_le
        · intro m hm
          rw [mem_sdiff] at hm
          exact mem_erase.2 ⟨fun h => hm.2 (h ▸ by simp [Nb]), hm.1⟩
        · rw [hVe]; omega
      rw [hrec, heq]
      have := (ih (N - 1) (by omega) (V.erase k) hVe hinjE hfixE).1
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at this
      simp only [pow_succ]
      nlinarith [pow_nonneg (show (0 : ℚ) ≤ 6/5 by norm_num) M]
    · -- one neighbour `m`
      have hcard2 : (V ∩ Nb σ V k).card = 2 := by omega
      have hm : ∃ m ∈ V ∩ Nb σ V k, m ≠ k := by
        by_contra hcon
        push Not at hcon
        have : V ∩ Nb σ V k ⊆ {k} := fun m hm => mem_singleton.2 (hcon m hm)
        have := card_le_card this
        simp at this
        omega
      obtain ⟨m, hmVN, hmk⟩ := hm
      have hmV := (mem_inter.1 hmVN).1
      have hmN := (mem_inter.1 hmVN).2
      have hmsmall : ((V.erase k) ∩ Nb σ (V.erase k) m).card ≤ 2 := by
        simp only [Nb, mem_insert, mem_filter] at hmN
        rcases hmN with h | h | h
        · exact absurd h hmk
        · rw [h]; exact small_after_erase_image σ V hinj k hk
        · exact small_after_erase_preimage σ V hinj k m h.2
      have hE := (ih (N - 1) (by omega) (V.erase k) hVe hinjE hfixE).2
        ⟨m, mem_erase.2 ⟨hmk, hmV⟩, hmsmall⟩
      have hS := (ih (N - 2) (by omega) (V \ Nb σ V k) (by omega) hinjS hfixS).1
      rw [hrec]
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      simp only [show M + 2 - 1 = M + 1 by omega, Nat.add_sub_cancel, pow_succ] at hE hS ⊢
      nlinarith [pow_nonneg (show (0 : ℚ) ≤ 6/5 by norm_num) M]
  refine ⟨?_, hsmall⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · rw [card_eq_zero.1 hV, Zi_empty]; simp
  by_cases hex : ∃ k ∈ V, (V ∩ Nb σ V k).card ≤ 2
  · have := hsmall hex
    have h6 : (0 : ℚ) ≤ (6/5) ^ N := by positivity
    linarith
  · push Not at hex
    obtain ⟨k, hk⟩ : V.Nonempty := card_pos.1 (hV ▸ hNpos)
    have hk3 := hex k hk
    have hle3 := card_inter_Nb_le σ V hinj k
    have hsd := card_sdiff_Nb σ V k
    have hσkV : σ k ∈ V := by
      by_contra hcon
      have hsub : V ∩ Nb σ V k ⊆ insert k (V.filter (fun m => σ m = k)) := by
        intro a ha
        rw [mem_inter] at ha
        simp only [Nb, mem_insert] at ha
        rcases ha.2 with h | h | h
        · rw [h]; exact mem_insert_self _ _
        · exact absurd (h ▸ ha.1) hcon
        · exact mem_insert_of_mem h
      have := card_le_card hsub
      have := card_insert_le k (V.filter (fun m => σ m = k))
      have := card_filter_preimage_le σ V hinj k
      omega
    have hrec := Zi_rec σ V k hk (hfix k hk)
    have hVe : (V.erase k).card = N - 1 := by rw [card_erase_of_mem hk, hV]
    have hinjE : Set.InjOn σ ((V.erase k : Finset (Fin n)) : Set (Fin n)) :=
      hinj.mono fun x hx => mem_of_mem_erase (mem_coe.1 hx)
    have hfixE : ∀ m ∈ V.erase k, σ m ≠ m := fun m hm => hfix m (mem_of_mem_erase hm)
    have hinjS : Set.InjOn σ ((V \ Nb σ V k : Finset (Fin n)) : Set (Fin n)) :=
      hinj.mono fun x hx => (mem_sdiff.1 (mem_coe.1 hx)).1
    have hfixS : ∀ m ∈ V \ Nb σ V k, σ m ≠ m := fun m hm => hfix m (mem_sdiff.1 hm).1
    have hE := (ih (N - 1) (by omega) (V.erase k) hVe hinjE hfixE).2
      ⟨σ k, mem_erase.2 ⟨hfix k hk, hσkV⟩, small_after_erase_image σ V hinj k hk⟩
    have hS := (ih (N - 3) (by omega) (V \ Nb σ V k) (by omega) hinjS hfixS).1
    rw [hrec]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
    simp only [show M + 3 - 1 = M + 2 by omega, Nat.add_sub_cancel, pow_succ] at hE hS ⊢
    nlinarith [pow_nonneg (show (0 : ℚ) ≤ 6/5 by norm_num) M]

end Chain

section Field

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ} (e : K ≃+ (Fin n → ZMod 2))

/-- Weight of `x` in the coordinates `e`. -/
def wt (x : K) : ℕ := (Finset.univ.filter fun i => e x i ≠ 0).card

/-- `x` and `y` have disjoint supports in the coordinates `e`. -/
def Disj (x y : K) : Prop := ∀ i, e x i * e y i = 0

instance instDecidableDisj (x y : K) : Decidable (Disj e x y) :=
  inferInstanceAs (Decidable (∀ i, e x i * e y i = 0))

/-- `R(t)`: the weighted number of disjoint pairs `(x, t x)`. -/
def R (t : K) : ℚ := ∑ x : K, if Disj e x (t * x) then (1/2 : ℚ) ^ (wt e x + wt e (t * x)) else 0

/-- `L(t)`: the plain number of disjoint pairs `(x, t x)`. -/
def L (t : K) : ℕ := (Finset.univ.filter fun x : K => Disj e x (t * x)).card

/-- `Q(c)`: weighted number of disjoint nonzero pairs `(x, y)` with `(c x, c y)` disjoint. -/
def Q (c : K) : ℚ := ∑ x : K, ∑ y : K,
  if x ≠ 0 ∧ y ≠ 0 ∧ Disj e x y ∧ Disj e (c * x) (c * y)
  then (1/2 : ℚ) ^ (wt e x + wt e y + wt e (c * x) + wt e (c * y)) else 0

/-- `R` restricted to the pairs of total weight at most `w`. -/
def R_le (w : ℕ) (t : K) : ℚ := ∑ x : K,
  if Disj e x (t * x) ∧ wt e x + wt e (t * x) ≤ w then (1/2 : ℚ) ^ (wt e x + wt e (t * x)) else 0

include e in
theorem card_K : Fintype.card K = 2 ^ n := by
  rw [Fintype.card_congr e.toEquiv]; simp

theorem ite_Disj_eq_W {M : Type*} [CommRing M] (z : M) (x y : K) :
    (if Disj e x y then z ^ (wt e x + wt e y) else 0) = W z (e x) (e y) := by
  rw [W_eq]; rfl

theorem R_eq_W (t : K) : R e t = ∑ x, W (1/2 : ℚ) (e x) (e (t * x)) := by
  simp only [R, ite_Disj_eq_W]

theorem L_eq_W (t : K) : (L e t : ℚ) = ∑ x, W (1 : ℚ) (e x) (e (t * x)) := by
  simp only [L, ← ite_Disj_eq_W, one_pow]
  rw [natCast_card_filter]

/-- Swap the sum over multipliers `t` with the sum over `x`; `t ↦ t x` is a bijection for `x ≠ 0`. -/
theorem sum_t_all {M : Type*} [AddCommMonoid M] (g : K → K → M) :
    ∑ t : K, ∑ x : K, g x (t * x) = Fintype.card K • g 0 0 + ∑ x ∈ univ.erase 0, ∑ y, g x y := by
  rw [sum_comm, ← add_sum_erase _ _ (mem_univ (0 : K))]
  congr 1
  · simp [sum_const, card_univ]
  · refine sum_congr rfl fun x hx => ?_
    exact Equiv.sum_comp (Equiv.mulRight₀ x (ne_of_mem_erase hx)) (fun y => g x y)

theorem sum_sum_e {M : Type*} [AddCommMonoid M] (g : (Fin n → ZMod 2) → (Fin n → ZMod 2) → M) :
    ∑ x : K, ∑ y : K, g (e x) (e y) = ∑ u, ∑ v, g u v := by
  rw [← e.toEquiv.sum_comp (fun u => ∑ v, g u v)]
  refine sum_congr rfl fun x _ => ?_
  exact e.toEquiv.sum_comp (fun v => g (e x) v)

theorem sum_e {M : Type*} [AddCommMonoid M] (g : (Fin n → ZMod 2) → M) :
    ∑ x : K, g (e x) = ∑ u, g u := e.toEquiv.sum_comp g

/-- Master identity over all multipliers. -/
theorem sum_t_W {M : Type*} [CommRing M] (z : M) :
    ∑ t : K, ∑ x : K, W z (e x) (e (t * x)) = 2 ^ n + (1 + 2 * z) ^ n - (1 + z) ^ n := by
  rw [sum_t_all (fun x y => W z (e x) (e y)), card_K e, map_zero, W_zero_zero]
  rw [sum_erase_eq_sub (mem_univ _), sum_sum_e e (W z), map_zero, sum_e e (W z 0),
    sum_sum_W, sum_W_zero_left]
  simp; ring

theorem sum_x_W_zero {M : Type*} [CommRing M] (z : M) :
    ∑ x : K, W z (e x) (e (0 * x)) = (1 + z) ^ n := by
  simp only [zero_mul, map_zero]
  rw [sum_e e (fun u => W z u 0), sum_W_zero_right]

/-- Master identity over the nonzero multipliers. -/
theorem sum_t_ne_W {M : Type*} [CommRing M] (z : M) :
    ∑ t ∈ univ.erase 0, ∑ x : K, W z (e x) (e (t * x)) = 2 ^ n + (1 + 2 * z) ^ n - 2 * (1 + z) ^ n := by
  rw [sum_erase_eq_sub (mem_univ _), sum_t_W, sum_x_W_zero]; ring

/-! ### A8 -/

theorem A8 (T : ℚ) (hT : 0 < T) :
    ∑ t ∈ (univ.erase (0 : K)).filter (fun t => T ≤ R e t), R e t
      ≤ (∑ t ∈ univ.erase 0, R e t ^ 2) / T := by
  rw [sum_div]
  calc ∑ t ∈ (univ.erase (0 : K)).filter (fun t => T ≤ R e t), R e t
      ≤ ∑ t ∈ (univ.erase (0 : K)).filter (fun t => T ≤ R e t), R e t ^ 2 / T := by
        refine sum_le_sum fun t ht => ?_
        have h := (mem_filter.1 ht).2
        rw [le_div_iff₀ hT, sq]
        exact mul_le_mul_of_nonneg_left h (hT.le.trans h)
    _ ≤ ∑ t ∈ univ.erase (0 : K), R e t ^ 2 / T :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => by positivity

/-! ### A1, A2 -/

theorem R_zero : R e 0 = (3/2 : ℚ) ^ n := by
  rw [R_eq_W, sum_x_W_zero]; norm_num

theorem R_one : R e 1 = 1 := by
  have h : ∀ x : K, Disj e x (1 * x) ↔ x = 0 := by
    intro x
    simp only [Disj, one_mul]
    constructor
    · intro hx
      apply e.injective
      funext i
      simpa using hx i
    · rintro rfl i; simp
  simp only [R, h]
  rw [sum_ite_eq' univ (0 : K)]
  simp [wt]

theorem sum_R : ∑ t : K, R e t = 2 ^ (n + 1) - (3/2 : ℚ) ^ n := by
  simp only [R_eq_W]
  rw [sum_t_W]; norm_num; ring

theorem A1 : ∑ t : K, R e t = 2 ^ (n + 1) - (3/2 : ℚ) ^ n ∧ R e 0 = (3/2 : ℚ) ^ n ∧ R e 1 = 1 :=
  ⟨sum_R e, R_zero e, R_one e⟩

theorem A2 : ∑ t ∈ univ.erase (0 : K), (L e t : ℚ) = 3 ^ n - 2 ^ n := by
  simp only [L_eq_W]
  rw [sum_t_ne_W]; norm_num; ring

/-! ### A6 -/

/-- Indicator vector of a set of coordinates. -/
def ind (I : Finset (Fin n)) : Fin n → ZMod 2 := fun i => if i ∈ I then 1 else 0

omit e in
theorem ind_eq_sum (I : Finset (Fin n)) : ind I = ∑ k ∈ I, Pi.single k (1 : ZMod 2) := by
  funext i
  simp [ind, Finset.sum_apply, Pi.single_apply]

omit e in
theorem vwt_ind (I : Finset (Fin n)) : vwt (ind I) = I.card := by
  unfold vwt ind
  congr 1
  ext i
  simp

omit e in
theorem ind_injective : Function.Injective (ind (n := n)) := by
  intro I J h
  ext i
  have := congrFun h i
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp_all [ind]

theorem basis_ne_zero (j : Fin n) : e.symm (Pi.single j 1) ≠ 0 := by
  intro h
  have h1 : (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) = 0 := by
    rw [← e.apply_symm_apply (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2), h, map_zero]
  have := congrFun h1 j
  simp at this

theorem basis_injective {j l : Fin n} (h : e.symm (Pi.single j 1) = e.symm (Pi.single l 1)) :
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/e43a72308e74/sp324/lean/check_pairplane.lean · wm__gh_jkivilin_ba121c45_2
    j = l := by
  have h1 := congrFun (e.symm.injective h) j
  by_contra hjl
  simp [hjl] at h1

/-- L5 without chains: unit columns `t b_k = b_(σ k)` with `σ(U)` disjoint from `U` give
`R(t) ≥ (5/4)^|U|`. -/
theorem A6 (t : K) (U : Finset (Fin n)) (σ : Fin n → Fin n)
    (hσ : ∀ k ∈ U, t * e.symm (Pi.single k 1) = e.symm (Pi.single (σ k) 1))
    (hU : ∀ k ∈ U, σ k ∉ U) : (5/4 : ℚ) ^ U.card ≤ R e t := by
  have hinj : Set.InjOn σ U := by
    intro k hk l hl hkl
    have h1 := hσ k hk
    have h2 := hσ l hl
    rw [hkl, ← h2] at h1
    have ht : t ≠ 0 := by
      rintro rfl
      exact basis_ne_zero e (σ l) (by rw [← h2, zero_mul])
    exact basis_injective e (mul_left_cancel₀ ht h1)
  have himg : ∀ I ∈ U.powerset, e (t * e.symm (ind I)) = ind (I.image σ) := by
    intro I hI
    have hIU := mem_powerset.1 hI
    rw [ind_eq_sum, map_sum, mul_sum, sum_congr rfl (fun k hk => hσ k (hIU hk)), ← map_sum,
      e.apply_symm_apply, ind_eq_sum, sum_image (hinj.mono (by simpa using hIU))]
  have hterm : ∀ I ∈ U.powerset,
      (if Disj e (e.symm (ind I)) (t * e.symm (ind I))
        then (1/2 : ℚ) ^ (wt e (e.symm (ind I)) + wt e (t * e.symm (ind I))) else 0)
        = (1/4 : ℚ) ^ I.card * 1 ^ (U.card - I.card) := by
    intro I hI
    have hIU := mem_powerset.1 hI
    have hD : Disj e (e.symm (ind I)) (t * e.symm (ind I)) := by
      intro i
      rw [himg I hI, e.apply_symm_apply]
      simp only [ind, mem_image]
      split_ifs with h1 h2
      · obtain ⟨k, hk, rfl⟩ := h2
        exact absurd (hIU h1) (hU k (hIU hk))
      · simp
      · simp
      · simp
    have hw1 : wt e (e.symm (ind I)) = I.card := by
      simp only [wt, e.apply_symm_apply]; exact vwt_ind I
    have hw2 : wt e (t * e.symm (ind I)) = I.card := by
      simp only [wt, himg I hI]
      rw [show (univ.filter fun i => ind (I.image σ) i ≠ 0).card = vwt (ind (I.image σ)) from rfl,
        vwt_ind, card_image_of_injOn (hinj.mono (by simpa using hIU))]
    simp only [hD, ↓reduceIte]
    rw [hw1, hw2, one_pow, mul_one, ← two_mul, pow_mul]
    norm_num
  have hxinj : Set.InjOn (fun I => e.symm (ind I)) (U.powerset : Set (Finset (Fin n))) :=
    fun I _ J _ h => ind_injective (e.symm.injective h)
  calc (5/4 : ℚ) ^ U.card = (1/4 + 1) ^ U.card := by norm_num
    _ = ∑ I ∈ U.powerset, (1/4 : ℚ) ^ I.card * 1 ^ (U.card - I.card) :=
        (sum_pow_mul_eq_add_pow _ _ _).symm
    _ = ∑ I ∈ U.powerset, (if Disj e (e.symm (ind I)) (t * e.symm (ind I))
          then (1/2 : ℚ) ^ (wt e (e.symm (ind I)) + wt e (t * e.symm (ind I))) else 0) :=
        (sum_congr rfl hterm).symm
    _ = ∑ x ∈ U.powerset.image (fun I => e.symm (ind I)),
          (if Disj e x (t * x) then (1/2 : ℚ) ^ (wt e x + wt e (t * x)) else 0) :=
        (sum_image (f := fun x =>
          if Disj e x (t * x) then (1/2 : ℚ) ^ (wt e x + wt e (t * x)) else 0) hxinj).symm
    _ ≤ R e t := by
        unfold R
        refine sum_le_univ_sum_of_nonneg fun x => ?_
        split_ifs <;> positivity

/-! ### A7 -/

/-- L6: every pair `j ≠ k` gives exactly one multiplier `t ∉ {0, 1}` with `t b_k = b_j`. -/
theorem A7 : ∑ t ∈ (univ.erase (0 : K)).erase 1,
    (univ.filter fun k : Fin n => ∃ j, t * e.symm (Pi.single k 1) = e.symm (Pi.single j 1)).card
      = n * (n - 1) := by
  simp only [card_filter]
  rw [sum_comm]
  have hk : ∀ k : Fin n, ∑ t ∈ (univ.erase (0 : K)).erase 1,
      (if ∃ j, t * e.symm (Pi.single k 1) = e.symm (Pi.single j 1) then 1 else 0) = n - 1 := by
    intro k
    rw [← card_filter]
    have hbk := basis_ne_zero e k
    have hset : ((univ.erase (0 : K)).erase 1).filter
        (fun t => ∃ j, t * e.symm (Pi.single k 1) = e.symm (Pi.single j 1))
        = (univ.erase k).image (fun j => e.symm (Pi.single j 1) * (e.symm (Pi.single k 1))⁻¹) := by
      ext t
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_image, ne_eq]
      constructor
      · rintro ⟨⟨ht1, _⟩, j, hj⟩
        refine ⟨j, ?_, ?_⟩
        · rintro rfl
          apply ht1
          have : t * e.symm (Pi.single j 1) = 1 * e.symm (Pi.single j 1) := by rw [hj, one_mul]
          exact mul_right_cancel₀ hbk this
        · rw [← hj]; field_simp
      · rintro ⟨j, hjk, rfl⟩
        refine ⟨⟨?_, ?_⟩, j, ?_⟩
        · intro h1
          apply hjk
          apply basis_injective e
          rw [mul_inv_eq_one₀ hbk] at h1
          exact h1
        · exact mul_ne_zero (basis_ne_zero e j) (inv_ne_zero hbk)
        · field_simp
    rw [hset, card_image_of_injOn, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    intro j _ l _ hjl
    exact basis_injective e (mul_right_cancel₀ (inv_ne_zero hbk) hjl)
  rw [sum_congr rfl (fun k _ => hk k), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### A3 -/

omit e in
theorem cw_half (a b : ZMod 2) :
    cw (1/2 : ℚ) a b = (1/2) * ((if a = 0 then 1 else 0) + (if b = 0 then 1 else 0)) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> norm_num [cw]

omit e in
theorem W_half_eq (u v : Fin n → ZMod 2) :
    W (1/2 : ℚ) u v = (1/2) ^ n * ∑ A : Finset (Fin n),
      if (∀ i ∈ A, u i = 0) ∧ (∀ i, i ∉ A → v i = 0) then 1 else 0 := by
  simp only [W, cw_half, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_boole, prod_boole, ite_zero_mul_ite_zero, mul_one]
  simp [mem_sdiff]

/-- Subset-sum form of `R` (321 REVIEW). -/
theorem A3 (t : K) : R e t = (1/2 : ℚ) ^ n * ∑ A : Finset (Fin n),
    ((univ.filter fun x : K => (∀ i ∈ A, e x i = 0) ∧ (∀ i, i ∉ A → e (t * x) i = 0)).card : ℚ) := by
  rw [R_eq_W]
  simp only [W_half_eq, ← mul_sum, natCast_card_filter]
  rw [sum_comm]

/-! ### A9 -/

open Polynomial in
/-- `φ_w(p) = ∑_(j ≤ w) p_j 2^-j`: truncated evaluation at `1/2`. -/
noncomputable def phi (w : ℕ) : ℚ[X] →ₗ[ℚ] ℚ := ∑ j ∈ range (w + 1), ((1/2 : ℚ) ^ j) • lcoeff ℚ j

open Polynomial in
theorem phi_apply (w : ℕ) (p : ℚ[X]) :
    phi w p = ∑ j ∈ range (w + 1), (1/2 : ℚ) ^ j * p.coeff j := by
  simp [phi, LinearMap.sum_apply]

open Polynomial in
theorem phi_X_pow (w m : ℕ) : phi w (X ^ m) = if m ≤ w then (1/2 : ℚ) ^ m else 0 := by
  rw [phi_apply]
  simp [coeff_X_pow]

open Polynomial in
theorem phi_C (w : ℕ) (a : ℚ) : phi w (C a) = a := by
  rw [phi_apply]
  simp [coeff_C]

open Polynomial in
theorem phi_one_add_X_pow (w : ℕ) :
    phi w ((1 + X) ^ n) = ∑ j ∈ range (w + 1), (1/2 : ℚ) ^ j * n.choose j := by
  rw [phi_apply]
  simp [coeff_one_add_X_pow]

open Polynomial in
theorem phi_one_add_two_X_pow (w : ℕ) :
    phi w ((1 + 2 * X) ^ n) = ∑ j ∈ range (w + 1), (n.choose j : ℚ) := by
  have h : (1 + 2 * X : ℚ[X]) ^ n = C (2 ^ n) * (X + C (1/2)) ^ n := by
    have h2 : (C 2 : ℚ[X]) * C (1/2) = 1 := by rw [← C_mul]; norm_num
    rw [map_pow, ← mul_pow, mul_add, h2, map_ofNat]
    ring
  rw [phi_apply, h]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow]
  rcases le_or_gt j n with hj | hj
  · have h2 : (1/2 : ℚ) ^ j * (1/2) ^ (n - j) = (1/2) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hj]
    calc (1/2 : ℚ) ^ j * (2 ^ n * ((1/2) ^ (n - j) * n.choose j))
        = (2 ^ n * ((1/2) ^ j * (1/2) ^ (n - j))) * n.choose j := by ring
      _ = n.choose j := by rw [h2, ← mul_pow]; norm_num
  · simp [Nat.choose_eq_zero_of_lt hj]

open Polynomial in
omit e in
theorem phi_W (w : ℕ) (u v : Fin n → ZMod 2) :
    phi w (W (X : ℚ[X]) u v)
      = if (∀ i, u i * v i = 0) ∧ vwt u + vwt v ≤ w then (1/2 : ℚ) ^ (vwt u + vwt v) else 0 := by
  rw [W_eq]
  by_cases hD : ∀ i, u i * v i = 0
  · simp only [hD, implies_true, true_and, ↓reduceIte, phi_X_pow]
  · simp only [hD, false_and, ↓reduceIte, map_zero]

open Polynomial in
theorem R_le_eq_phi (w : ℕ) (t : K) :
    R_le e w t = phi w (∑ x, W (X : ℚ[X]) (e x) (e (t * x))) := by
  rw [map_sum]
  simp only [phi_W]
  rfl

theorem tail_identity (n w : ℕ) :
    1 + ∑ j ∈ range (w + 1), ((n.choose j : ℚ) - 2 * ((1/2) ^ j * n.choose j))
      = ∑ j ∈ Icc 2 w, (n.choose j : ℚ) * (2 ^ j - 2) / 2 ^ j := by
  have key : ∀ j : ℕ, (n.choose j : ℚ) - 2 * ((1/2) ^ j * n.choose j)
      = n.choose j * (2 ^ j - 2) / 2 ^ j := by
    intro j
    rw [one_div_pow]
    field_simp
  induction w with
  | zero => norm_num
  | succ w ih =>
    rw [sum_range_succ, ← add_assoc, ih]
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · norm_num
      ring
    · rw [sum_Icc_succ_top (by omega), key]

open Polynomial in
/-- L9: the low-weight part of the pair-plane mass is explicit for every basis. -/
theorem A9 (w : ℕ) : ∑ t ∈ univ.erase (0 : K), (R_le e w t - 1)
    = ∑ j ∈ Icc 2 w, (n.choose j : ℚ) * (2 ^ j - 2) / 2 ^ j := by
  have h2 : (2 : ℚ[X]) ^ n = C (2 ^ n) := by rw [map_pow, map_ofNat]
  have h3 : ∀ p : ℚ[X], phi w (2 * p) = 2 * phi w p := by
    intro p
    rw [← map_ofNat C 2, C_mul', map_smul, smul_eq_mul]
  rw [← tail_identity, sum_sub_distrib]
  simp only [R_le_eq_phi, ← map_sum]
  rw [sum_t_ne_W, h2, map_sub, map_add, h3, phi_C, phi_one_add_two_X_pow, phi_one_add_X_pow,
    sum_erase_eq_sub (mem_univ _), sum_const, card_univ, card_K e, sum_sub_distrib, mul_sum]
  simp
  ring

/-! ### A5 -/

omit e in
theorem count_a (b c : Fin n → ZMod 2) :
    ∑ a : Fin n → ZMod 2, (if (∀ i, a i * b i = 0) ∧ (∀ i, a i * c i = 0) ∧ (∀ i, b i * c i = 0)
      then (1 : ℚ) else 0) = 2 ^ n * W (1/2 : ℚ) c b := by
  have h : ∀ a : Fin n → ZMod 2,
      (if (∀ i, a i * b i = 0) ∧ (∀ i, a i * c i = 0) ∧ (∀ i, b i * c i = 0) then (1 : ℚ) else 0)
        = ∏ i, (if a i * b i = 0 ∧ a i * c i = 0 ∧ b i * c i = 0 then 1 else 0) := by
    intro a
    rw [prod_boole]
    simp only [mem_univ, true_implies, forall_and]
  simp only [h]
  rw [sum_prod_vec (fun i α => if α * b i = 0 ∧ α * c i = 0 ∧ b i * c i = 0 then (1 : ℚ) else 0),
    W, show (2 : ℚ) ^ n = ∏ _i : Fin n, (2 : ℚ) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_zmod2]
  rcases zmod2_cases (b i) with h1 | h1 <;> rcases zmod2_cases (c i) with h2 | h2 <;>
    norm_num [h1, h2, cw]

/-- L1: the pair plane `A_2 = t A_3` meets the aligned image in `2^n R(t)` points. -/
theorem A5 (t : K) : ((univ.filter fun p : K × K × K =>
    Disj e p.1 p.2.1 ∧ Disj e p.1 p.2.2 ∧ Disj e p.2.1 p.2.2 ∧ p.2.1 = t * p.2.2).card : ℚ)
      = 2 ^ n * R e t := by
  rw [natCast_card_filter, Fintype.sum_prod_type]
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/e43a72308e74/sp324/lean/check_pairplane.lean · wm__gh_jkivilin_ba121c45_3
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ a : K, ∑ b : K, ∑ c : K,
      (if Disj e a b ∧ Disj e a c ∧ Disj e b c ∧ b = t * c then (1 : ℚ) else 0)
        = ∑ c : K, (if Disj e a (t * c) ∧ Disj e a c ∧ Disj e (t * c) c then 1 else 0) := by
    intro a
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    have h : ∀ b : K, (if Disj e a b ∧ Disj e a c ∧ Disj e b c ∧ b = t * c then (1 : ℚ) else 0)
        = if b = t * c then (if Disj e a (t * c) ∧ Disj e a c ∧ Disj e (t * c) c then 1 else 0)
          else 0 := by
      intro b
      by_cases hb : b = t * c
      · subst hb; simp
      · simp [hb]
    simp only [h]
    rw [sum_ite_eq' univ (t * c)]
    simp
  simp only [h1]
  rw [sum_comm, R_eq_W, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← count_a (e (t * c)) (e c)]
  exact sum_e e (fun α => if (∀ i, α i * e (t * c) i = 0) ∧ (∀ i, α i * e c i = 0) ∧
    (∀ i, e (t * c) i * e c i = 0) then (1 : ℚ) else 0)

/-! ### A4 -/

/-- The summand of `R`. -/
def fR (t x : K) : ℚ := if Disj e x (t * x) then (1/2 : ℚ) ^ (wt e x + wt e (t * x)) else 0

/-- The summand of `Q(c)` at a pair `(x, y)`, as a product of two `R`-type factors. -/
def G (x y c : K) : ℚ :=
  (if Disj e x y then (1/2 : ℚ) ^ (wt e x + wt e y) else 0) *
    (if Disj e (c * x) (c * y) then (1/2 : ℚ) ^ (wt e (c * x) + wt e (c * y)) else 0)

theorem fR_zero (t : K) : fR e t 0 = 1 := by
  simp [fR, Disj, wt]

theorem R_sq (t : K) : R e t ^ 2 = 2 * R e t - 1 + (∑ x ∈ univ.erase 0, fR e t x) ^ 2 := by
  have h : R e t = 1 + ∑ x ∈ univ.erase 0, fR e t x := by
    rw [← fR_zero e t, add_sum_erase _ _ (mem_univ _)]
    rfl
  rw [h]
  ring

theorem sum_erase_zero_mul {M : Type*} [AddCommMonoid M] (a : K) (ha : a ≠ 0) (g : K → M) :
    ∑ t ∈ univ.erase 0, g t = ∑ v ∈ univ.erase 0, g (v * a) := by
  refine sum_nbij' (fun t => t * a⁻¹) (fun v => v * a) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_erase, mem_univ, and_true, ne_eq] at ht ⊢
    exact mul_ne_zero ht (inv_ne_zero ha)
  · intro v hv
    simp only [mem_erase, mem_univ, and_true, ne_eq] at hv ⊢
    exact mul_ne_zero hv ha
  · intro t _
    simp [ha]
  · intro v _
    simp [ha]
  · intro t _
    simp [ha]

theorem Q_eq (c : K) : Q e c = ∑ x ∈ univ.erase 0, ∑ y ∈ univ.erase 0, G e x y c := by
  have h1 : ∀ x y : K, (if x ≠ 0 ∧ y ≠ 0 ∧ Disj e x y ∧ Disj e (c * x) (c * y)
      then (1/2 : ℚ) ^ (wt e x + wt e y + wt e (c * x) + wt e (c * y)) else 0)
        = if x ∈ univ.erase 0 then (if y ∈ univ.erase 0 then G e x y c else 0) else 0 := by
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hD1 : Disj e x y <;>
      by_cases hD2 : Disj e (c * x) (c * y) <;> simp [hx, hy, hD1, hD2, G, pow_add, mul_assoc]
  unfold Q
  simp only [h1]
  calc ∑ x : K, ∑ y : K,
        (if x ∈ univ.erase 0 then (if y ∈ univ.erase 0 then G e x y c else 0) else 0)
      = ∑ x : K, (if x ∈ univ.erase 0 then ∑ y : K, (if y ∈ univ.erase 0 then G e x y c else 0)
          else 0) := by
        refine sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
    _ = ∑ x ∈ univ.erase 0, ∑ y ∈ univ.erase 0, G e x y c := by
        rw [sum_ite_mem, univ_inter]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_ite_mem, univ_inter]

theorem sum_cross : ∑ t ∈ univ.erase (0 : K), (∑ x ∈ univ.erase 0, fR e t x) ^ 2
    = ∑ c ∈ univ.erase (0 : K), Q e c := by
  simp only [Q_eq]
  calc ∑ t ∈ univ.erase (0 : K), (∑ x ∈ univ.erase 0, fR e t x) ^ 2
      = ∑ t ∈ univ.erase (0 : K), ∑ x ∈ univ.erase 0, ∑ y ∈ univ.erase 0, fR e t x * fR e t y := by
        simp only [sq, sum_mul_sum]
    _ = ∑ x ∈ univ.erase (0 : K), ∑ t ∈ univ.erase 0, ∑ y ∈ univ.erase 0, fR e t x * fR e t y :=
        sum_comm
    _ = ∑ x ∈ univ.erase (0 : K), ∑ v ∈ univ.erase 0, ∑ c ∈ univ.erase 0, G e x v c := by
        refine sum_congr rfl fun x hx => ?_
        have hx0 : x ≠ 0 := ne_of_mem_erase hx
        rw [sum_erase_zero_mul x⁻¹ (inv_ne_zero hx0)]
        refine sum_congr rfl fun v _ => ?_
        rw [sum_erase_zero_mul x hx0]
        refine sum_congr rfl fun c _ => ?_
        have e1 : v * x⁻¹ * x = v := by field_simp
        have e2 : v * x⁻¹ * (c * x) = c * v := by field_simp
        simp only [fR, G, e1, e2]
    _ = ∑ x ∈ univ.erase (0 : K), ∑ c ∈ univ.erase 0, ∑ v ∈ univ.erase 0, G e x v c :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c ∈ univ.erase (0 : K), ∑ x ∈ univ.erase 0, ∑ v ∈ univ.erase 0, G e x v c := sum_comm

theorem sum_sum_ne {M : Type*} [AddCommGroup M] (g : K → K → M) :
    ∑ x ∈ univ.erase (0 : K), ∑ y ∈ univ.erase 0, g x y
      = ∑ x, ∑ y, g x y - ∑ y, g 0 y - ∑ x, g x 0 + g 0 0 := by
  simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib]
  abel

theorem Q_one : Q e 1 = (3/2 : ℚ) ^ n - 2 * (5/4 : ℚ) ^ n + 1 := by
  have hG : ∀ x y : K, G e x y 1 = W (1/4 : ℚ) (e x) (e y) := by
    intro x y
    rw [← ite_Disj_eq_W]
    simp only [G, one_mul]
    split_ifs
    · rw [← mul_pow]; norm_num
    · simp
  rw [Q_eq]
  simp only [hG]
  rw [sum_sum_ne (fun x y => W (1/4 : ℚ) (e x) (e y))]
  simp only [map_zero]
  rw [sum_sum_e e (W (1/4 : ℚ)), sum_e e (W (1/4 : ℚ) 0), sum_e e (fun u => W (1/4 : ℚ) u 0),
    sum_sum_W, sum_W_zero_left, sum_W_zero_right, W_zero_zero]
  norm_num
  ring

/-- L3: the second moment of `R` over the nonzero multipliers, and `Q(1)`. -/
theorem A4 : ∑ t ∈ univ.erase (0 : K), R e t ^ 2
      = 3 * 2 ^ n + 1 - 4 * (3/2 : ℚ) ^ n + ∑ c ∈ univ.erase (0 : K), Q e c
    ∧ Q e 1 = (3/2 : ℚ) ^ n - 2 * (5/4 : ℚ) ^ n + 1 := by
  refine ⟨?_, Q_one e⟩
  simp only [R_sq]
  rw [sum_add_distrib, sum_cross, sum_sub_distrib, ← mul_sum, sum_erase_eq_sub (mem_univ _),
    sum_erase_eq_sub (mem_univ _), sum_R, R_zero, sum_const, card_univ, card_K e]
  simp
  ring

/-! ### Part B lemmas: `∑ (R - 1)^2 = ∑ Q`, the pointwise bound `(5/4)^n`, the s-form -/

/-- `Σ = ∑_(t ≠ 0) (R(t) - 1)^2` equals `∑_(c ≠ 0) Q(c)`. -/
theorem sum_sq_sub_one : ∑ t ∈ univ.erase (0 : K), (R e t - 1) ^ 2 = ∑ c ∈ univ.erase (0 : K), Q e c := by
  have h1 : ∀ t : K, (R e t - 1) ^ 2 = R e t ^ 2 - 2 * R e t + 1 := fun t => by ring
  have hR : ∑ t ∈ univ.erase (0 : K), R e t = 2 ^ (n + 1) - 2 * (3/2 : ℚ) ^ n := by
    rw [sum_erase_eq_sub (mem_univ _), sum_R, R_zero]; ring
  have hc : ∑ t ∈ univ.erase (0 : K), (1 : ℚ) = 2 ^ n - 1 := by
    rw [sum_erase_eq_sub (mem_univ _), sum_const, card_univ, card_K e]; simp
  simp only [h1]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, (A4 e).1, hR, hc]
  ring

omit e in
theorem W_zero_right_eq {M : Type*} [CommRing M] (z : M) (u : Fin n → ZMod 2) :
    W z u 0 = z ^ vwt u := by
  rw [W_eq]
  simp [vwt]

/-- Pointwise bound in every basis (Cauchy-Schwarz): `R(t) ≤ (5/4)^n` for `t ≠ 0`. -/
theorem R_le_five_fourths (t : K) (ht : t ≠ 0) : R e t ≤ (5/4 : ℚ) ^ n := by
  have hsum : ∀ g : K → ℚ, ∑ x : K, g (t * x) = ∑ y : K, g y :=
    fun g => Equiv.sum_comp (Equiv.mulLeft₀ t ht) g
  have hq : ∑ x : K, ((1/2 : ℚ) ^ wt e x) ^ 2 = (5/4 : ℚ) ^ n := by
    have : ∀ x : K, ((1/2 : ℚ) ^ wt e x) ^ 2 = W (1/4 : ℚ) (e x) 0 := by
      intro x
      rw [W_zero_right_eq, ← pow_mul, mul_comm, pow_mul]
      norm_num
      rfl
    simp only [this]
    rw [sum_e e (fun u => W (1/4 : ℚ) u 0), sum_W_zero_right]
    norm_num
  have hle : R e t ≤ ∑ x : K, (1/2 : ℚ) ^ wt e x * (1/2 : ℚ) ^ wt e (t * x) := by
    unfold R
    refine sum_le_sum fun x _ => ?_
    split_ifs
    · rw [pow_add]
    · positivity
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun x : K => (1/2 : ℚ) ^ wt e x)
    (fun x : K => (1/2 : ℚ) ^ wt e (t * x))
  rw [hq, hsum (fun y => ((1/2 : ℚ) ^ wt e y) ^ 2), hq, ← sq] at hcs
  have h0 : 0 ≤ R e t := by
    unfold R
    exact sum_nonneg fun x _ => by split_ifs <;> positivity
  have h2 : R e t ^ 2 ≤ ((5/4 : ℚ) ^ n) ^ 2 :=
    le_trans (pow_le_pow_left₀ h0 hle 2) hcs
  exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 h2

include e in
theorem add_self_K (x : K) : x + x = 0 := by
  apply e.injective
  rw [map_add, map_zero]
  funext i
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  simpa using this (e x i)

omit e in
theorem W_half_sform (a b : Fin n → ZMod 2) :
    W (1/2 : ℚ) a (b + a) = if (∀ i, b i = 0 → a i = 0) then (1/2 : ℚ) ^ vwt b else 0 := by
  have hc : ∀ α β : ZMod 2, cw (1/2 : ℚ) α (β + α)
      = (if β = 0 then 1 else 1/2) * (if (β = 0 → α = 0) then 1 else 0) := by
    intro α β
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases α with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl <;>
      simp only [h11, add_zero, zero_add] <;> norm_num [cw]
  simp only [W, Pi.add_apply, hc, prod_mul_distrib]
  rw [prod_boole]
  simp only [prod_ite, prod_const_one, prod_const, one_mul, mem_univ, true_implies]
  split_ifs <;> simp [vwt]

/-- The s-form: `R(t) = ∑_s 2^(-|s|) [supp((1 + t)⁻¹ s) ⊆ supp s]` for `t ≠ 1`. -/
theorem R_sform (t : K) (ht : t ≠ 1) : R e t = ∑ s : K,
    if (∀ i, e s i = 0 → e ((1 + t)⁻¹ * s) i = 0) then (1/2 : ℚ) ^ wt e s else 0 := by
  have h1 : (1 + t) ≠ 0 := by
    intro h
    apply ht
    have h3 : 1 + t + t = 1 := by rw [add_assoc, add_self_K e, add_zero]
    rwa [h, zero_add] at h3
  have hr : (1 + t)⁻¹ ≠ 0 := inv_ne_zero h1
  rw [R_eq_W, ← Equiv.sum_comp (Equiv.mulLeft₀ _ hr)]
  refine sum_congr rfl fun s _ => ?_
  have hts : t * ((1 + t)⁻¹ * s) = s + (1 + t)⁻¹ * s := by
    have : (1 + t) * ((1 + t)⁻¹ * s) = s := by rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul]
    have h3 : t * ((1 + t)⁻¹ * s) + ((1 + t)⁻¹ * s + (1 + t)⁻¹ * s)
        = (1 + t) * ((1 + t)⁻¹ * s) + (1 + t)⁻¹ * s := by ring
    rwa [add_self_K e, add_zero, this] at h3
  show W (1/2 : ℚ) (e ((1 + t)⁻¹ * s)) (e (t * ((1 + t)⁻¹ * s))) = _
  rw [hts, map_add, W_half_sform]
  rfl

/-! ### Part B: multipliers with a low-weight disjoint pair are negligible -/

/-- Nonzero multipliers whose line carries a disjoint nonzero pair of total weight at most `w`. -/
def Slow (w : ℕ) : Finset K := (univ.erase 0).filter fun t =>
  ∃ x : K, x ≠ 0 ∧ Disj e x (t * x) ∧ wt e x + wt e (t * x) ≤ w

/-- `R(t) - 1` restricted to the pairs of total weight greater than `w`. -/
def R_gt (w : ℕ) (t : K) : ℚ := ∑ x : K,
  if x ≠ 0 ∧ Disj e x (t * x) ∧ w < wt e x + wt e (t * x)
  then (1/2 : ℚ) ^ (wt e x + wt e (t * x)) else 0

theorem R_eq_one_add (t : K) : R e t = 1 + ∑ x ∈ univ.erase 0, fR e t x := by
  rw [← fR_zero e t, add_sum_erase _ _ (mem_univ _)]
  rfl

theorem fR_nonneg (t x : K) : 0 ≤ fR e t x := by
  unfold fR; split_ifs <;> positivity

theorem R_ge_one (t : K) : 1 ≤ R e t := by
  rw [R_eq_one_add]
  linarith [sum_nonneg fun x (_ : x ∈ univ.erase (0 : K)) => fR_nonneg e t x]

theorem R_sub_one_eq_R_gt (w : ℕ) (t : K) (hs : t ∉ Slow e w) (ht0 : t ≠ 0) :
    R e t - 1 = R_gt e w t := by
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/rungs/e43a72308e74/sp324/lean/check_pairplane.lean · wm__gh_jkivilin_ba121c45_4
  rw [R_eq_one_add, add_sub_cancel_left]
  unfold R_gt
  rw [← add_sum_erase _ _ (mem_univ (0 : K))]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
  refine sum_congr rfl fun x hx => ?_
  have hx0 : x ≠ 0 := ne_of_mem_erase hx
  unfold fR
  by_cases hD : Disj e x (t * x)
  · by_cases hw : w < wt e x + wt e (t * x)
    · simp [hx0, hD, hw]
    · exfalso
      apply hs
      exact mem_filter.2 ⟨mem_erase.2 ⟨ht0, mem_univ _⟩, x, hx0, hD, by omega⟩
  · simp [hD]

theorem R_le_sub_one_nonneg (w : ℕ) (t : K) : 0 ≤ R_le e w t - 1 := by
  unfold R_le
  rw [← add_sum_erase _ _ (mem_univ (0 : K))]
  have h0 : (if Disj e 0 (t * 0) ∧ wt e 0 + wt e (t * 0) ≤ w
      then (1/2 : ℚ) ^ (wt e 0 + wt e (t * 0)) else 0) = 1 := by
    simp [Disj, wt]
  rw [h0, add_sub_cancel_left]
  exact sum_nonneg fun x _ => by split_ifs <;> positivity

theorem R_le_sub_one_ge (w : ℕ) (t : K) (hs : t ∈ Slow e w) : (1/2 : ℚ) ^ w ≤ R_le e w t - 1 := by
  obtain ⟨_, x, hx0, hD, hw⟩ := mem_filter.1 hs
  unfold R_le
  rw [← add_sum_erase _ _ (mem_univ (0 : K))]
  have h0 : (if Disj e 0 (t * 0) ∧ wt e 0 + wt e (t * 0) ≤ w
      then (1/2 : ℚ) ^ (wt e 0 + wt e (t * 0)) else 0) = 1 := by
    simp [Disj, wt]
  rw [h0, add_sub_cancel_left]
  calc (1/2 : ℚ) ^ w ≤ (1/2 : ℚ) ^ (wt e x + wt e (t * x)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
    _ = (if Disj e x (t * x) ∧ wt e x + wt e (t * x) ≤ w
          then (1/2 : ℚ) ^ (wt e x + wt e (t * x)) else 0) := by simp [hD, hw]
    _ ≤ ∑ y ∈ univ.erase 0, (if Disj e y (t * y) ∧ wt e y + wt e (t * y) ≤ w
          then (1/2 : ℚ) ^ (wt e y + wt e (t * y)) else 0) :=
        single_le_sum (f := fun y => if Disj e y (t * y) ∧ wt e y + wt e (t * y) ≤ w
          then (1/2 : ℚ) ^ (wt e y + wt e (t * y)) else 0)
          (fun y _ => by split_ifs <;> positivity) (mem_erase.2 ⟨hx0, mem_univ _⟩)

/-- At most `2^w ∑_(2 ≤ j ≤ w) C(n,j) (2^j - 2) / 2^j` multipliers carry a pair of weight `≤ w` (by A9). -/
theorem card_Slow_le (w : ℕ) : ((Slow e w).card : ℚ) * (1/2) ^ w
    ≤ ∑ j ∈ Icc 2 w, (n.choose j : ℚ) * (2 ^ j - 2) / 2 ^ j := by
  rw [← A9 e w]
  calc ((Slow e w).card : ℚ) * (1/2) ^ w = ∑ t ∈ Slow e w, (1/2 : ℚ) ^ w := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Slow e w, (R_le e w t - 1) := sum_le_sum fun t ht => R_le_sub_one_ge e w t ht
    _ ≤ ∑ t ∈ univ.erase (0 : K), (R_le e w t - 1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun t _ _ => R_le_sub_one_nonneg e w t

/-- B3: `Σ ≤ |S_w| (5/4)^(2n) + ∑_(t ≠ 0) R_(>w)(t)^2`. -/
theorem B3 (w : ℕ) : ∑ t ∈ univ.erase (0 : K), (R e t - 1) ^ 2
    ≤ (Slow e w).card * ((5/4 : ℚ) ^ n) ^ 2 + ∑ t ∈ univ.erase (0 : K), R_gt e w t ^ 2 := by
  have hsplit : ∀ t ∈ univ.erase (0 : K), (R e t - 1) ^ 2
      ≤ (if t ∈ Slow e w then ((5/4 : ℚ) ^ n) ^ 2 else 0) + R_gt e w t ^ 2 := by
    intro t ht
    have ht0 := ne_of_mem_erase ht
    split_ifs with hs
    · have h1 : 0 ≤ R e t - 1 := by linarith [R_ge_one e t]
      have h2 : R e t - 1 ≤ (5/4 : ℚ) ^ n := by linarith [R_le_five_fourths e t ht0]
      have h3 : (R e t - 1) ^ 2 ≤ ((5/4 : ℚ) ^ n) ^ 2 := pow_le_pow_left₀ h1 h2 2
      linarith [sq_nonneg (R_gt e w t)]
    · rw [R_sub_one_eq_R_gt e w t hs ht0, zero_add]
  calc ∑ t ∈ univ.erase (0 : K), (R e t - 1) ^ 2
      ≤ ∑ t ∈ univ.erase (0 : K), ((if t ∈ Slow e w then ((5/4 : ℚ) ^ n) ^ 2 else 0)
          + R_gt e w t ^ 2) := sum_le_sum hsplit
    _ = (Slow e w).card * ((5/4 : ℚ) ^ n) ^ 2 + ∑ t ∈ univ.erase (0 : K), R_gt e w t ^ 2 := by
        have hsub : Slow e w ⊆ univ.erase 0 := filter_subset _ _
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 hsub, sum_const, nsmul_eq_mul]

/-! ### Optional: L5 with chains -/

theorem unit_cols_injOn (t : K) (U : Finset (Fin n)) (σ : Fin n → Fin n)
    (hσ : ∀ k ∈ U, t * e.symm (Pi.single k 1) = e.symm (Pi.single (σ k) 1)) :
    Set.InjOn σ U := by
  intro k hk l hl hkl
  have h1 := hσ k hk
  have h2 := hσ l hl
  rw [hkl, ← h2] at h1
  have ht : t ≠ 0 := by
    rintro rfl
    exact basis_ne_zero e (σ l) (by rw [← h2, zero_mul])
  exact basis_injective e (mul_left_cancel₀ ht h1)

/-- `R(t)` is at least the independence polynomial at `1/4` of the unit-column graph. -/
theorem R_ge_Zi (t : K) (U : Finset (Fin n)) (σ : Fin n → Fin n)
    (hσ : ∀ k ∈ U, t * e.symm (Pi.single k 1) = e.symm (Pi.single (σ k) 1)) :
    Zi σ U ≤ R e t := by
  have hinj := unit_cols_injOn e t U σ hσ
  have himg : ∀ I ∈ U.powerset, e (t * e.symm (ind I)) = ind (I.image σ) := by
    intro I hI
    have hIU := mem_powerset.1 hI
    rw [ind_eq_sum, map_sum, mul_sum, sum_congr rfl (fun k hk => hσ k (hIU hk)), ← map_sum,
      e.apply_symm_apply, ind_eq_sum, sum_image (hinj.mono (by simpa using hIU))]
  have hterm : ∀ I ∈ U.powerset.filter (Indep σ),
      (if Disj e (e.symm (ind I)) (t * e.symm (ind I))
        then (1/2 : ℚ) ^ (wt e (e.symm (ind I)) + wt e (t * e.symm (ind I))) else 0)
        = (1/4 : ℚ) ^ I.card := by
    intro I hI
    obtain ⟨hIp, hind⟩ := mem_filter.1 hI
    have hIU := mem_powerset.1 hIp
    have hD : Disj e (e.symm (ind I)) (t * e.symm (ind I)) := by
      intro i
      rw [himg I hIp, e.apply_symm_apply]
      simp only [ind, mem_image]
      split_ifs with h1 h2
      · obtain ⟨k, hk, rfl⟩ := h2
        exact absurd h1 (hind k hk)
      · simp
      · simp
      · simp
    have hw1 : wt e (e.symm (ind I)) = I.card := by
      simp only [wt, e.apply_symm_apply]; exact vwt_ind I
    have hw2 : wt e (t * e.symm (ind I)) = I.card := by
      simp only [wt, himg I hIp]
      rw [show (univ.filter fun i => ind (I.image σ) i ≠ 0).card = vwt (ind (I.image σ)) from rfl,
        vwt_ind, card_image_of_injOn (hinj.mono (by simpa using hIU))]
    simp only [hD, ↓reduceIte]
    rw [hw1, hw2, ← two_mul, pow_mul]
    norm_num
  have hxinj : Set.InjOn (fun I => e.symm (ind I))
      ((U.powerset.filter (Indep σ)) : Set (Finset (Fin n))) :=
    fun I _ J _ h => ind_injective (e.symm.injective h)
  calc Zi σ U = ∑ I ∈ U.powerset.filter (Indep σ), (if Disj e (e.symm (ind I)) (t * e.symm (ind I))
          then (1/2 : ℚ) ^ (wt e (e.symm (ind I)) + wt e (t * e.symm (ind I))) else 0) :=
        (sum_congr rfl hterm).symm
    _ = ∑ x ∈ (U.powerset.filter (Indep σ)).image (fun I => e.symm (ind I)),
          (if Disj e x (t * x) then (1/2 : ℚ) ^ (wt e x + wt e (t * x)) else 0) :=
        (sum_image (f := fun x =>
          if Disj e x (t * x) then (1/2 : ℚ) ^ (wt e x + wt e (t * x)) else 0) hxinj).symm
    _ ≤ R e t := by
        unfold R
        refine sum_le_univ_sum_of_nonneg fun x => ?_
        split_ifs <;> positivity

/-- L5 with chains: for `t ≠ 1`, unit columns `t b_k = b_(σ k)` (`k ∈ U`) give `R(t) ≥ (6/5)^|U|`. -/
theorem L5_chain (t : K) (ht : t ≠ 1) (U : Finset (Fin n)) (σ : Fin n → Fin n)
    (hσ : ∀ k ∈ U, t * e.symm (Pi.single k 1) = e.symm (Pi.single (σ k) 1)) :
    (6/5 : ℚ) ^ U.card ≤ R e t := by
  have hinj := unit_cols_injOn e t U σ hσ
  have hfix : ∀ k ∈ U, σ k ≠ k := by
    intro k hk hkk
    apply ht
    have h := hσ k hk
    rw [hkk] at h
    exact mul_right_cancel₀ (basis_ne_zero e k) (h.trans (one_mul _).symm)
  exact ((Zi_bound σ U.card U rfl hinj hfix).1).trans (R_ge_Zi e t U σ hσ)

end Field

end SP324

#print axioms SP324.A1
#print axioms SP324.A2
#print axioms SP324.A3
#print axioms SP324.A4
#print axioms SP324.A5
#print axioms SP324.A6
#print axioms SP324.A7
#print axioms SP324.A8
#print axioms SP324.A9
#print axioms SP324.sum_sq_sub_one
#print axioms SP324.R_le_five_fourths
#print axioms SP324.R_sform
#print axioms SP324.card_Slow_le
#print axioms SP324.B3
#print axioms SP324.Zi_bound
#print axioms SP324.R_ge_Zi
#print axioms SP324.L5_chain

-- End of nexp-cards/rungs/e43a72308e74/sp324/lean/check_pairplane.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_ba121c45
