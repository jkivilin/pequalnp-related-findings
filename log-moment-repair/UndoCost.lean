import Mathlib

/-
  log-moment-repair/UndoCost.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_cb88b159.
-/

/-!
# Moment-preserving changes of a table have support at least `2^(t+1)`

A table is a function `f : (Fin k → Bool) → ℤ`. Its moment at a set `S` of coordinates is the
sum of `f x` over the points `x` that are `true` on all of `S`.

* `moment_support`: if `f ≠ 0` and all moments at sets of at most `t` coordinates vanish, then
  `f` is nonzero in at least `2^(t+1)` points. (The minimum distance of the dual Reed–Muller
  code, over `ℤ`.)
* `moment_zero_of_le`: if `k ≤ t`, such an `f` is zero.
* `bool_tables_differ`: two Boolean tables with the same moments up to degree `t` are equal or
  differ in at least `2^(t+1)` points.
* `parity_moments`, `parity_support`: for `k = t + 1` the sign table `∏ (±1)` has all moments of
  degree at most `t` equal to zero and support exactly `2^(t+1)`, so the bound is attained.

Proof of the first: induction on `k`, splitting on coordinate `0` into `f₀`, `f₁`. Sets without
`0` give the moments of `f₀ + f₁`; sets with `0` give the moments of `f₁` one degree lower.
If `f₀ + f₁ ≠ 0` its support is inside that of `f`. Otherwise `f₀ = -f₁`, so the support of `f`
is twice that of `f₁`.
-/

namespace SP89

open Finset

/-- The indicator of "true on all of `S`". -/
def ind {k : ℕ} (S : Finset (Fin k)) (x : Fin k → Bool) : ℤ :=
  if ∀ i ∈ S, x i = true then 1 else 0

/-- A sum over points, split on coordinate `0`. -/
theorem sum_cons {M : Type} [AddCommMonoid M] {k : ℕ} (g : (Fin (k + 1) → Bool) → M) :
    ∑ x, g x = ∑ y : Fin k → Bool, g (Fin.cons false y) + ∑ y : Fin k → Bool, g (Fin.cons true y) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Bool))
    (fun p => g (Fin.cons p.1 p.2)) g (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]

theorem ind_succ {k : ℕ} (S : Finset (Fin k)) (b : Bool) (y : Fin k → Bool) :
    ind (S.map (Fin.succEmb k)) (Fin.cons b y : Fin (k + 1) → Bool) = ind S y := by
  unfold ind
  congr 1
  simp [Finset.mem_map]

theorem ind_zero {k : ℕ} (S : Finset (Fin k)) (b : Bool) (y : Fin k → Bool) :
    ind (insert 0 (S.map (Fin.succEmb k))) (Fin.cons b y : Fin (k + 1) → Bool)
      = if b = true then ind S y else 0 := by
  unfold ind
  cases b <;> simp [Finset.mem_map]

theorem card_zero {k : ℕ} (S : Finset (Fin k)) :
    (insert 0 (S.map (Fin.succEmb k))).card = S.card + 1 := by
  rw [Finset.card_insert_of_notMem, Finset.card_map]
  simp [Finset.mem_map, Fin.succ_ne_zero]

/-- The number of nonzero entries. -/
def supp {k : ℕ} (f : (Fin k → Bool) → ℤ) : ℕ := (Finset.univ.filter (fun x => f x ≠ 0)).card

theorem supp_eq_sum {k : ℕ} (f : (Fin k → Bool) → ℤ) :
    supp f = ∑ x, if f x ≠ 0 then 1 else 0 := by
  unfold supp
  rw [Finset.card_filter]

theorem supp_cons {k : ℕ} (f : (Fin (k + 1) → Bool) → ℤ) :
    supp f = supp (fun y : Fin k → Bool => f (Fin.cons false y))
      + supp (fun y : Fin k → Bool => f (Fin.cons true y)) := by
  rw [supp_eq_sum, supp_eq_sum, supp_eq_sum, sum_cons]

theorem supp_pos {k : ℕ} (f : (Fin k → Bool) → ℤ) (hf : f ≠ 0) : 1 ≤ supp f := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra h
    exact hf (funext fun x => by
      by_contra hx
      exact h ⟨x, hx⟩)
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

theorem supp_add_le {k : ℕ} (g h : (Fin k → Bool) → ℤ) : supp (fun y => g y + h y) ≤ supp g + supp h := by
  rw [supp_eq_sum, supp_eq_sum, supp_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  by_cases h1 : g y = 0
  · by_cases h2 : h y = 0 <;> simp [h1, h2]
  · by_cases h2 : h y = 0
    · simp [h1, h2]
    · simp only [h1, h2, ne_eq, not_false_eq_true, ite_true]
      split_ifs <;> omega

theorem supp_neg {k : ℕ} (g : (Fin k → Bool) → ℤ) : supp (fun y => -g y) = supp g := by
  unfold supp
  simp

/-- The support bound, with the moments written with `ind`. -/
theorem moment_support' : ∀ (k t : ℕ) (f : (Fin k → Bool) → ℤ), f ≠ 0 →
    (∀ S : Finset (Fin k), S.card ≤ t → ∑ x, f x * ind S x = 0) → 2 ^ (t + 1) ≤ supp f
  | 0, t, f, hf, hm => by
    exfalso
    apply hf
    funext x
    have h := hm ∅ (by simp)
    have e : (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    rw [e, Finset.sum_singleton] at h
    simpa [ind] using h
  | k + 1, t, f, hf, hm => by
    obtain ⟨f0, hf0⟩ : ∃ f0 : (Fin k → Bool) → ℤ, f0 = fun y => f (Fin.cons false y) := ⟨_, rfl⟩
    obtain ⟨f1, hf1⟩ : ∃ f1 : (Fin k → Bool) → ℤ, f1 = fun y => f (Fin.cons true y) := ⟨_, rfl⟩
    have hs : supp f = supp f0 + supp f1 := by rw [hf0, hf1]; exact supp_cons f
    -- moments of f0 + f1
    have hsum : ∀ S : Finset (Fin k), S.card ≤ t → ∑ y, (f0 y + f1 y) * ind S y = 0 := by
      intro S hS
      have h := hm (S.map (Fin.succEmb k)) (by rw [Finset.card_map]; exact hS)
      rw [sum_cons] at h
      simp only [ind_succ] at h
      rw [← h, ← Finset.sum_add_distrib, hf0, hf1]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    -- moments of f1, one degree lower
    have hone : ∀ S : Finset (Fin k), S.card + 1 ≤ t → ∑ y, f1 y * ind S y = 0 := by
      intro S hS
      have h := hm (insert 0 (S.map (Fin.succEmb k))) (by rw [card_zero]; exact hS)
      rw [sum_cons] at h
      simp only [ind_zero] at h
      rw [hf1]
      simpa using h
    by_cases hg : (fun y => f0 y + f1 y) = 0
    · -- f0 = -f1
      have e0 : f0 = fun y => -f1 y := by
        funext y
        have := congrFun hg y
        simp only [Pi.zero_apply] at this
        omega
      have hf1ne : f1 ≠ 0 := by
        intro h1
        apply hf
        funext x
        have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
        rw [hx]
        cases hb : x 0 with
        | false =>
          have : f0 (Fin.tail x) = 0 := by rw [e0, h1]; simp
          rw [hf0] at this
          exact this
        | true =>
          have : f1 (Fin.tail x) = 0 := by rw [h1]; rfl
          rw [hf1] at this
          exact this
      have hs1 : 2 ^ t ≤ supp f1 := by
        cases t with
        | zero => exact supp_pos f1 hf1ne
        | succ t' => exact moment_support' k t' f1 hf1ne (fun S hS => hone S (by omega))
      rw [hs, e0, supp_neg, pow_succ]
      omega
    · have h1 := moment_support' k t (fun y => f0 y + f1 y) hg hsum
      have h2 := supp_add_le f0 f1
      omega

/-- **The support bound.** A nonzero integer table whose moments of degree at most `t` all
vanish is nonzero in at least `2^(t+1)` points. -/
theorem moment_support (k t : ℕ) (f : (Fin k → Bool) → ℤ) (hf : f ≠ 0)
    (hm : ∀ S : Finset (Fin k), S.card ≤ t →
      ∑ x : Fin k → Bool, f x * (if ∀ i ∈ S, x i = true then 1 else 0) = 0) :
    2 ^ (t + 1) ≤ (Finset.univ.filter (fun x => f x ≠ 0)).card :=
  moment_support' k t f hf hm

/-- With at least as many degrees as coordinates, the table is zero. -/
theorem moment_zero_of_le (k t : ℕ) (hkt : k ≤ t) (f : (Fin k → Bool) → ℤ)
    (hm : ∀ S : Finset (Fin k), S.card ≤ t →
      ∑ x : Fin k → Bool, f x * (if ∀ i ∈ S, x i = true then 1 else 0) = 0) : f = 0 := by
  by_contra hf
  have h := moment_support k t f hf hm
  have hle : (Finset.univ.filter (fun x : Fin k → Bool => f x ≠ 0)).card ≤ 2 ^ k := by
    have := Finset.card_le_univ (Finset.univ.filter (fun x : Fin k → Bool => f x ≠ 0))
    simpa using this
  have hp : 2 ^ k < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- Two Boolean tables with the same moments up to degree `t` are equal or differ in at least
`2^(t+1)` points. -/
theorem bool_tables_differ (k t : ℕ) (A B : (Fin k → Bool) → Bool)
    (hm : ∀ S : Finset (Fin k), S.card ≤ t →
      ∑ x : Fin k → Bool, (if A x = true then (1 : ℤ) else 0) * (if ∀ i ∈ S, x i = true then 1 else 0)
        = ∑ x : Fin k → Bool, (if B x = true then (1 : ℤ) else 0)
          * (if ∀ i ∈ S, x i = true then 1 else 0)) :
    A = B ∨ 2 ^ (t + 1) ≤ (Finset.univ.filter (fun x => A x ≠ B x)).card := by
  by_cases hAB : A = B
  · exact Or.inl hAB
  · right
    obtain ⟨f, hf⟩ : ∃ f : (Fin k → Bool) → ℤ,
        f = fun x => (if A x = true then (1 : ℤ) else 0) - (if B x = true then 1 else 0) := ⟨_, rfl⟩
    have hne : ∀ x, f x ≠ 0 ↔ A x ≠ B x := by
      intro x
      rw [hf]
      dsimp only
      cases A x <;> cases B x <;> simp
    have hf0 : f ≠ 0 := by
      intro h0
      apply hAB
      funext x
      by_contra hx
      exact (hne x).mpr hx (by rw [h0]; rfl)
    have h := moment_support k t f hf0 (fun S hS => by
      have := hm S hS
      rw [hf]
      simp only [sub_mul]
      rw [Finset.sum_sub_distrib, this, sub_self])
    have e : (Finset.univ.filter (fun x => f x ≠ 0)) = Finset.univ.filter (fun x => A x ≠ B x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hne x
    rw [e] at h
    exact h

/-! ## The bound is attained -/

/-- The sign table: the product of `1` (true) and `-1` (false) over all coordinates. -/
def parity {k : ℕ} (x : Fin k → Bool) : ℤ := ∏ i, if x i = true then 1 else -1

theorem parity_ne_zero {k : ℕ} (x : Fin k → Bool) : parity x ≠ 0 := by
  unfold parity
  rw [Finset.prod_ne_zero_iff]
  intro i _
  split_ifs <;> norm_num

theorem parity_flip {k : ℕ} (x : Fin k → Bool) (j : Fin k) :
    parity (Function.update x j (!x j)) = -parity x := by
  unfold parity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => if x i = true then (1 : ℤ) else -1)
      (Finset.mem_univ j)]
  have e : ∏ i ∈ Finset.univ.erase j, (if Function.update x j (!x j) i = true then (1 : ℤ) else -1)
      = ∏ i ∈ Finset.univ.erase j, (if x i = true then (1 : ℤ) else -1) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e, Function.update_self]
  cases x j <;> simp

/-- All moments of the sign table at fewer than all coordinates vanish. -/
theorem parity_moments (k : ℕ) (S : Finset (Fin k)) (hS : S.card < k) :
    ∑ x : Fin k → Bool, parity x * (if ∀ i ∈ S, x i = true then 1 else 0) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ∉ S := by
    by_contra h
    have hall : ∀ j : Fin k, j ∈ S := fun j => by
      by_contra hj
      exact h ⟨j, hj⟩
    have : S = Finset.univ := Finset.eq_univ_of_forall hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hS
    exact lt_irrefl _ hS
  apply Finset.sum_involution (fun x _ => Function.update x j (!x j))
-- github.com/jkivilin/pequalnp-related-findings · log-moment-repair/UndoCost.lean · wm__gh_jkivilin_cb88b159_1
  · intro x _
    have hind : (∀ i ∈ S, Function.update x j (!x j) i = true) ↔ ∀ i ∈ S, x i = true := by
      constructor
      · intro h i hi
        have := h i hi
        rwa [Function.update_of_ne (fun hij => hj (by rw [← hij]; exact hi))] at this
      · intro h i hi
        rw [Function.update_of_ne (fun hij => hj (by rw [← hij]; exact hi))]
        exact h i hi
    rw [parity_flip]
    simp only [hind]
    ring
  · intro x _ _ hx
    have := congrFun hx j
    rw [Function.update_self] at this
    cases h : x j <;> rw [h] at this <;> simp at this
  · intro x _
    funext i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Function.update_of_ne hij]
  · intro x _
    exact Finset.mem_univ _

/-- For `k = t + 1` the sign table is nonzero everywhere: its support is exactly `2^(t+1)`. -/
theorem parity_support (t : ℕ) :
    (Finset.univ.filter (fun x : Fin (t + 1) → Bool => parity x ≠ 0)).card = 2 ^ (t + 1) := by
  have e : (Finset.univ.filter (fun x : Fin (t + 1) → Bool => parity x ≠ 0)) = Finset.univ := by
    ext x
    simp [parity_ne_zero]
  rw [e]
  simp

end SP89


namespace SP94

open SP89

/-- **Undoing one bit.** If the signed change `δ` has the moments of `-c` times the point `x0`
up to degree `t`, and `δ` does not cancel `c` at `x0`, then `δ` is nonzero in at least
`2^(t+1) - 1` points. -/
theorem undo_cost (k t : ℕ) (δ : (Fin k → Bool) → ℤ) (x0 : Fin k → Bool) (c : ℤ)
    (h0 : δ x0 + c ≠ 0)
    (hm : ∀ S : Finset (Fin k), S.card ≤ t →
      ∑ x : Fin k → Bool, δ x * (if ∀ i ∈ S, x i = true then 1 else 0)
        = -(c * (if ∀ i ∈ S, x0 i = true then 1 else 0))) :
    2 ^ (t + 1) ≤ (Finset.univ.filter (fun x => δ x ≠ 0)).card + 1 := by
  have hf : (fun x => δ x + if x = x0 then c else 0) ≠ 0 := by
    intro h
    have := congrFun h x0
    simp only [↓reduceIte, Pi.zero_apply] at this
    exact h0 this
  have hmom : ∀ S : Finset (Fin k), S.card ≤ t →
      ∑ x : Fin k → Bool, (δ x + if x = x0 then c else 0) * (if ∀ i ∈ S, x i = true then 1 else 0)
        = 0 := by
    intro S hS
    have e : ∀ x : Fin k → Bool,
        (δ x + if x = x0 then c else 0) * (if ∀ i ∈ S, x i = true then (1 : ℤ) else 0)
          = δ x * (if ∀ i ∈ S, x i = true then 1 else 0)
            + (if x = x0 then c * (if ∀ i ∈ S, x0 i = true then (1 : ℤ) else 0) else 0) := by
      intro x
      by_cases hx : x = x0
      · subst hx; simp only [↓reduceIte]; ring
      · simp only [hx, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, hm S hS,
      Finset.sum_ite_eq' Finset.univ x0]
    simp
  have h := moment_support k t _ hf hmom
  have hsub : (Finset.univ.filter (fun x => δ x + (if x = x0 then c else 0) ≠ 0))
      ⊆ insert x0 (Finset.univ.filter (fun x => δ x ≠ 0)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_cases hxx : x = x0
    · rw [hxx]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have := hx.2
      simpa [hxx] using this
  have h2 := Finset.card_le_card hsub
  have h3 := Finset.card_insert_le x0 (Finset.univ.filter (fun x => δ x ≠ 0))
  omega

/-- The same for Boolean tables: if `b1` has the moments of `b0` with the bit at `x0` pushed
against its sign (`b0` plus `-(1 - 2·b0(x0))` at `x0`), up to degree `t`, then `b1` differs from
`b0` in at least `2^(t+1) - 1` points. `b0` is arbitrary. -/
theorem undo_cost_bool (k t : ℕ) (b0 b1 : (Fin k → Bool) → Bool) (x0 : Fin k → Bool)
    (hm : ∀ S : Finset (Fin k), S.card ≤ t →
      ∑ x : Fin k → Bool, ((if b1 x = true then (1 : ℤ) else 0) - (if b0 x = true then 1 else 0))
          * (if ∀ i ∈ S, x i = true then 1 else 0)
        = -((1 - 2 * (if b0 x0 = true then (1 : ℤ) else 0))
            * (if ∀ i ∈ S, x0 i = true then 1 else 0))) :
    2 ^ (t + 1) ≤ (Finset.univ.filter (fun x => b1 x ≠ b0 x)).card + 1 := by
  have h := undo_cost k t
    (fun x => (if b1 x = true then (1 : ℤ) else 0) - (if b0 x = true then 1 else 0)) x0
    (1 - 2 * (if b0 x0 = true then (1 : ℤ) else 0))
    (by cases b0 x0 <;> cases b1 x0 <;> simp) hm
  have e : (Finset.univ.filter
      (fun x => (if b1 x = true then (1 : ℤ) else 0) - (if b0 x = true then 1 else 0) ≠ 0))
      = Finset.univ.filter (fun x => b1 x ≠ b0 x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases b0 x <;> cases b1 x <;> simp
  rw [e] at h
  exact h

end SP94


namespace SP94

open SP89

private theorem wm__gh_jkivilin_cb88b159_1 : True := trivial

theorem ifp {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

theorem ifn {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  simp [h]

/-- The number of `true` coordinates of a pattern. -/
def wt {r : ℕ} (a : Fin r → Bool) : ℕ := (Finset.univ.filter (fun i => a i = true)).card

/-- A pattern of weight at most `j` that is `true` on the support of a pattern `a0` of weight `j`
is `a0`. -/
theorem eq_of_ind {r j : ℕ} {a a0 : Fin r → Bool} (ha0 : wt a0 = j) (ha : wt a ≤ j)
    (h : ∀ i ∈ Finset.univ.filter (fun i => a0 i = true), a i = true) : a = a0 := by
  have hsub : Finset.univ.filter (fun i => a0 i = true) ⊆ Finset.univ.filter (fun i => a i = true) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by unfold wt at ha ha0; omega)
  funext i
  have hi : i ∈ Finset.univ.filter (fun i => a0 i = true) ↔ i ∈ Finset.univ.filter (fun i => a i = true) := by
    rw [heq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases h1 : a i <;> cases h2 : a0 i <;> simp [h1, h2] at hi ⊢

/-- **Support inside a top slice.** `f` is a table on patterns times free points, zero on patterns
of weight above `j`, with all moments of degree at most `t` equal to zero. If `f` is not zero on
the slice of a pattern `a0` of weight exactly `j`, it is nonzero in at least `2^(t-j+1)` points
of that slice. -/
theorem slice_support (r n t j : ℕ) (hj : j ≤ t) (f : (Fin r → Bool) → (Fin n → Bool) → ℤ)
    (hZ : ∀ a z, j < wt a → f a z = 0)
    (hm : ∀ (SR : Finset (Fin r)) (SF : Finset (Fin n)), SR.card + SF.card ≤ t →
      ∑ a : Fin r → Bool, ∑ z : Fin n → Bool, f a z * (ind SR a * ind SF z) = 0)
    (a0 : Fin r → Bool) (ha0 : wt a0 = j) (hne : f a0 ≠ 0) :
    2 ^ (t - j + 1) ≤ supp (f a0) := by
  apply moment_support' n (t - j) (f a0) hne
  intro SF hSF
  have h := hm (Finset.univ.filter (fun i => a0 i = true)) SF (by unfold wt at ha0; omega)
  rw [Finset.sum_eq_single a0] at h
  · have e : ind (Finset.univ.filter (fun i => a0 i = true)) a0 = 1 := by
      unfold ind
      exact ifp (fun i hi => (Finset.mem_filter.mp hi).2)
    rw [← h]
    apply Finset.sum_congr rfl
    intro z _
    rw [e, one_mul]
  · intro a _ hane
    apply Finset.sum_eq_zero
    intro z _
    by_cases hw : j < wt a
    · rw [hZ a z hw, zero_mul]
    · have hi : ind (Finset.univ.filter (fun i => a0 i = true)) a = 0 := by
        unfold ind
        exact ifn (fun hall => hane (eq_of_ind ha0 (by omega) hall))
      rw [hi, zero_mul, mul_zero]
  · intro h0
    exact absurd (Finset.mem_univ a0) h0

/-- **Undoing one bit in each of several top slices.** `δ` is a signed change on the domain
"patterns of weight at most `j`" (zero elsewhere). `P` is a set of patterns of weight exactly `j`,
and in the slice of each `a ∈ P` there is a point `y a` with a nonzero amount `c a` that `δ` does
not cancel. If `δ` has the moments of `-∑_{a∈P} c a · (point (a, y a))` up to degree `t`, then
`δ` is nonzero in at least `|P|·(2^(t-j+1) - 1)` points. -/
theorem slice_cost (r n t j : ℕ) (hj : j ≤ t) (δ : (Fin r → Bool) → (Fin n → Bool) → ℤ)
    (hZ : ∀ a z, j < wt a → δ a z = 0)
    (P : Finset (Fin r → Bool)) (hP : ∀ a ∈ P, wt a = j)
    (y : (Fin r → Bool) → (Fin n → Bool)) (c : (Fin r → Bool) → ℤ)
    (h0 : ∀ a ∈ P, δ a (y a) + c a ≠ 0)
    (hm : ∀ (SR : Finset (Fin r)) (SF : Finset (Fin n)), SR.card + SF.card ≤ t →
      ∑ a : Fin r → Bool, ∑ z : Fin n → Bool, δ a z * (ind SR a * ind SF z)
        = -(∑ a ∈ P, c a * (ind SR a * ind SF (y a)))) :
    P.card * 2 ^ (t - j + 1) ≤ (∑ a : Fin r → Bool, supp (δ a)) + P.card := by
  obtain ⟨f, hf⟩ : ∃ f : (Fin r → Bool) → (Fin n → Bool) → ℤ,
      f = fun a z => δ a z + if a ∈ P ∧ z = y a then c a else 0 := ⟨_, rfl⟩
  have hfZ : ∀ a z, j < wt a → f a z = 0 := by
    intro a z hw
    rw [hf]
    have hnP : a ∉ P := fun ha => by have := hP a ha; omega
    simp [hZ a z hw, hnP]
  have hfm : ∀ (SR : Finset (Fin r)) (SF : Finset (Fin n)), SR.card + SF.card ≤ t →
      ∑ a : Fin r → Bool, ∑ z : Fin n → Bool, f a z * (ind SR a * ind SF z) = 0 := by
    intro SR SF hS
    have inner : ∀ a : Fin r → Bool,
        ∑ z : Fin n → Bool, (if a ∈ P ∧ z = y a then c a else 0) * (ind SR a * ind SF z)
          = if a ∈ P then c a * (ind SR a * ind SF (y a)) else 0 := by
      intro a
      by_cases ha : a ∈ P
      · rw [ifp ha, Finset.sum_eq_single (y a)]
        · simp [ha]
        · intro z _ hz
          simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ifn ha]
        apply Finset.sum_eq_zero
        intro z _
        simp [ha]
    have split : ∀ a : Fin r → Bool, ∑ z : Fin n → Bool, f a z * (ind SR a * ind SF z)
        = ∑ z : Fin n → Bool, δ a z * (ind SR a * ind SF z)
          + (if a ∈ P then c a * (ind SR a * ind SF (y a)) else 0) := by
      intro a
      rw [← inner a, ← Finset.sum_add_distrib, hf]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [Finset.sum_congr rfl (fun a _ => split a), Finset.sum_add_distrib, hm SR SF hS,
      Finset.sum_ite_mem, Finset.univ_inter]
    ring
  have key : ∀ a ∈ P, 2 ^ (t - j + 1) ≤ supp (δ a) + 1 := by
    intro a ha
    have hne : f a ≠ 0 := by
      intro h
      have := congrFun h (y a)
      rw [hf] at this
      simp only [ha, and_self, ↓reduceIte, Pi.zero_apply] at this
      exact h0 a ha this
    have h1 := slice_support r n t j hj f hfZ hfm a (hP a ha) hne
    have hsub : (Finset.univ.filter (fun z => f a z ≠ 0))
        ⊆ insert (y a) (Finset.univ.filter (fun z => δ a z ≠ 0)) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      by_cases hzy : z = y a
      · rw [hzy]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have := hz.2
        rw [hf] at this
        simpa [hzy] using this
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le (y a) (Finset.univ.filter (fun z => δ a z ≠ 0))
    unfold supp at h1 ⊢
    omega
  calc P.card * 2 ^ (t - j + 1) = ∑ _a ∈ P, 2 ^ (t - j + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ P, (supp (δ a) + 1) := Finset.sum_le_sum key
    _ = (∑ a ∈ P, supp (δ a)) + P.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ (∑ a : Fin r → Bool, supp (δ a)) + P.card := by
-- github.com/jkivilin/pequalnp-related-findings · log-moment-repair/UndoCost.lean · wm__gh_jkivilin_cb88b159_2
        have : ∑ a ∈ P, supp (δ a) ≤ ∑ a : Fin r → Bool, supp (δ a) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ P)
        omega

end SP94

#print axioms SP94.slice_support
#print axioms SP94.slice_cost
#print axioms SP94.undo_cost
#print axioms SP94.undo_cost_bool

-- End of log-moment-repair/UndoCost.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_cb88b159
