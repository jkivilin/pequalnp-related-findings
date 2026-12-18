import Mathlib

/-
  pathfinding/sp353/lean/HLOCore.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_7dab2b26.
-/

/-!
# Machine-free pieces of the Hu-Lu-Oliveira proof (ECCC TR25-203, "MINnKT in BPP iff NP in BPP")

Nothing here speaks of machines, time bounds or running times. A nondeterministic description
system is a map `out : D → W → Option X`: description `d` on guess `w` outputs `some x` or `none`
(the paper's bottom). The time bound `t` of `nK^t` is absorbed into `out` (runs over `t` steps
output `none`).

Contents, with the paper's numbering:
* `Describes`, `describes_unique`, `card_described_le`: the definition of `nK^t` with the time
  bound abstracted, and the counting fact behind Lemma 36.
* `guessCheck_describes`, `hash_isolation`, `language_compression_core`: the deterministic part and
  the union bound of the second proof of Theorem 4 (language compression for `pnK^t`).
* `LeC`, `lemma43_threshold`, `lemma43`: Lemma 43 (the symmetry-of-information surrogate) for an
  arbitrary complexity function `c`; it uses no property of programs.
* `lemma36_bound`: Lemma 36 from a counting hypothesis on `c`.
* `telescope`: the averaging step of the proof of Lemma 47.

The step that carries the NP-hardness (Lemma 46: a MINnKT algorithm used as a distinguisher for
the direct product generator, then Goldreich-Levin reconstruction) is computational and is not here.
-/

namespace HLO353

open Finset

section Describe

variable {D W X : Type*}

/-- `d` describes `x`: every guess gives `x` or bottom, and some guess gives `x`. -/
def Describes (out : D → W → Option X) (d : D) (x : X) : Prop :=
  (∀ w, out d w = none ∨ out d w = some x) ∧ ∃ w, out d w = some x

/-- A description describes at most one string. -/
theorem describes_unique {out : D → W → Option X} {d : D} {x y : X}
    (hx : Describes out d x) (hy : Describes out d y) : x = y := by
  obtain ⟨w, hw⟩ := hy.2
  rcases hx.1 w with h | h
  · rw [h] at hw
    cases hw
  · rw [h] at hw
    exact Option.some.inj hw

/-- Counting: the strings described by members of a finite set of descriptions are at most as
many as the descriptions. -/
theorem card_described_le [DecidableEq X] (out : D → W → Option X) (Ds : Finset D)
    (S : Finset X) (h : ∀ x ∈ S, ∃ d ∈ Ds, Describes out d x) : S.card ≤ Ds.card := by
  classical
  have hsub : S ⊆ Ds.biUnion (fun d => S.filter (fun x => Describes out d x)) := by
    intro x hx
    obtain ⟨d, hd, hdx⟩ := h x hx
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hx, hdx⟩⟩
  have hle : ∀ d ∈ Ds, (S.filter (fun x => Describes out d x)).card ≤ 1 := by
    intro d _
    rw [card_le_one]
    intro a ha b hb
    exact describes_unique (mem_filter.mp ha).2 (mem_filter.mp hb).2
  calc S.card ≤ (Ds.biUnion (fun d => S.filter (fun x => Describes out d x))).card :=
        card_le_card hsub
    _ ≤ ∑ d ∈ Ds, (S.filter (fun x => Describes out d x)).card := card_biUnion_le
    _ ≤ ∑ _d ∈ Ds, 1 := sum_le_sum hle
    _ = Ds.card := by simp

end Describe

section Compression

variable {α β I : Type*} [DecidableEq α] [DecidableEq β]

/-- Guess and check: on guess `w`, output `w` if `w ∈ A` and `g w = v`, else bottom. The stored
value `v` is the description. -/
def guessCheck (A : Finset α) (g : α → β) (v : β) (w : α) : Option α :=
  if w ∈ A ∧ g w = v then some w else none

/-- Deterministic part of Theorem 4: if `g` separates `x` from the rest of `A`, the value `g x`
describes `x` in the guess-and-check system of `(A, g)`. -/
theorem guessCheck_describes (A : Finset α) (g : α → β) (x : α) (hx : x ∈ A)
    (hiso : ∀ y ∈ A, y ≠ x → g y ≠ g x) :
    Describes (fun v w => guessCheck A g v w) (g x) x := by
  constructor
  · intro w
    dsimp only [guessCheck]
    by_cases hw : w ∈ A ∧ g w = g x
    · right
      simp only [hw.1, hw.2, and_self, ↓reduceIte]
      by_contra hne
      have hwx : w ≠ x := fun h => hne (by rw [h])
      exact hiso w hw.1 hwx hw.2
    · left
      simp only [hw, ↓reduceIte]
  · refine ⟨x, ?_⟩
    dsimp only [guessCheck]
    simp only [hx, and_self, ↓reduceIte]

/-- Union bound of Theorem 4: if each `y ≠ x` collides with `x` on at most a `2^-k` fraction of
the seeds and `4 |A| ≤ 2^k`, then at most a quarter of the seeds fail to separate `x` in `A`. -/
theorem hash_isolation [Fintype I] (h : I → α → β) (A : Finset α) (x : α) (k : ℕ)
    (hcoll : ∀ y, y ≠ x → (univ.filter fun i => h i y = h i x).card * 2 ^ k ≤ Fintype.card I)
    (hA : 4 * A.card ≤ 2 ^ k) :
    4 * (univ.filter fun i => ∃ y ∈ A, y ≠ x ∧ h i y = h i x).card ≤ Fintype.card I := by
  classical
  set bad := univ.filter fun i => ∃ y ∈ A, y ≠ x ∧ h i y = h i x
  have hsub : bad ⊆ (A.erase x).biUnion (fun y => univ.filter fun i => h i y = h i x) := by
    intro i hi
    obtain ⟨y, hyA, hyx, hyi⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hyx, hyA⟩, mem_filter.mpr ⟨mem_univ _, hyi⟩⟩
  have hbad : bad.card * 2 ^ k ≤ A.card * Fintype.card I := by
    calc bad.card * 2 ^ k
        ≤ ((A.erase x).biUnion (fun y => univ.filter fun i => h i y = h i x)).card * 2 ^ k :=
          Nat.mul_le_mul_right _ (card_le_card hsub)
      _ ≤ (∑ y ∈ A.erase x, (univ.filter fun i => h i y = h i x).card) * 2 ^ k :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ y ∈ A.erase x, (univ.filter fun i => h i y = h i x).card * 2 ^ k := sum_mul _ _ _
      _ ≤ ∑ _y ∈ A.erase x, Fintype.card I :=
          sum_le_sum (fun y hy => hcoll y (ne_of_mem_erase hy))
      _ = (A.erase x).card * Fintype.card I := by simp
      _ ≤ A.card * Fintype.card I := Nat.mul_le_mul_right _ card_erase_le
  have h4 : 4 * bad.card * 2 ^ k ≤ Fintype.card I * 2 ^ k := by
    calc 4 * bad.card * 2 ^ k = 4 * (bad.card * 2 ^ k) := by ring
      _ ≤ 4 * (A.card * Fintype.card I) := Nat.mul_le_mul_left _ hbad
      _ = (4 * A.card) * Fintype.card I := by ring
      _ ≤ 2 ^ k * Fintype.card I := Nat.mul_le_mul_right _ hA
      _ = Fintype.card I * 2 ^ k := by ring
  exact Nat.le_of_mul_le_mul_right h4 (by positivity)

open Classical in
/-- Theorem 4, machine-free core: for at least three quarters of the seeds `i`, the `k`-bit value
`h i x` describes `x` in the guess-and-check system of `(A, h i)`. -/
theorem language_compression_core [Fintype I] (h : I → α → β) (A : Finset α) (x : α)
    (hx : x ∈ A) (k : ℕ)
    (hcoll : ∀ y, y ≠ x → (univ.filter fun i => h i y = h i x).card * 2 ^ k ≤ Fintype.card I)
    (hA : 4 * A.card ≤ 2 ^ k) :
    4 * (univ.filter fun i =>
      ¬ Describes (fun v w => guessCheck A (h i) v w) (h i x) x).card ≤ Fintype.card I := by
  classical
  refine le_trans (Nat.mul_le_mul_left 4 (card_le_card ?_)) (hash_isolation h A x k hcoll hA)
  intro i hi
  have hnd := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hno
  push Not at hno
  exact hnd (guessCheck_describes A (h i) x hx (fun y hy hyx => hno y hy hyx))

end Compression

section Linear

/-- A concrete family for `hash_isolation`: seeds are `k × n` matrices over `ZMod 2` and the
hash of `x` is `M x`. Two distinct points collide on exactly a `2^-k` fraction of the seeds; the
inequality below is the half that `hash_isolation` needs. -/
theorem linear_collision (k n : ℕ) (x y : Fin n → ZMod 2) (hxy : y ≠ x) :
    (univ.filter fun M : Matrix (Fin k) (Fin n) (ZMod 2) => M.mulVec y = M.mulVec x).card * 2 ^ k
      ≤ Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, (y - x) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hxy (funext fun i => sub_eq_zero.mp (h i))
  have hd1 : (y - x) i0 = 1 := by
    generalize (y - x) i0 = a at hi0
    fin_cases a
    · exact absurd rfl hi0
    · rfl
  set E : (Fin k → ZMod 2) → Matrix (Fin k) (Fin n) (ZMod 2) :=
    fun u => Matrix.of fun j i => if i = i0 then u j else 0
  have hE : ∀ u, (E u).mulVec (y - x) = u := by
    intro u
    funext j
    simp only [E, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true, hd1, mul_one]
  set S := univ.filter fun M : Matrix (Fin k) (Fin n) (ZMod 2) => M.mulVec y = M.mulVec x
  have hS : ∀ M ∈ S, M.mulVec (y - x) = 0 := by
    intro M hM
    rw [Matrix.mulVec_sub, (mem_filter.mp hM).2, sub_self]
  have hcard : S.card * 2 ^ k = (S ×ˢ (univ : Finset (Fin k → ZMod 2))).card := by
    rw [card_product, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hcard, ← card_univ]
  refine card_le_card_of_injOn (fun p => p.1 + E p.2) (fun _ _ => mem_univ _) ?_
  intro p hp q hq hpq
  have hp1 := hS p.1 (mem_product.mp hp).1
  have hq1 := hS q.1 (mem_product.mp hq).1
  have hv := congrArg (fun M : Matrix (Fin k) (Fin n) (ZMod 2) => M.mulVec (y - x)) hpq
  simp only [Matrix.add_mulVec, hp1, hq1, hE, zero_add] at hv
  have h1 : p.1 = q.1 := by
    have := hpq
    simp only [hv] at this
    exact add_right_cancel this
  exact Prod.ext h1 hv

open Classical in
/-- Theorem 4's core with the linear family: if `4 |A| ≤ 2^k` and `x ∈ A`, then for at least three
quarters of the matrices `M`, the `k`-bit value `M x` describes `x` in the guess-and-check system
of `(A, M)`. -/
theorem language_compression_linear (k n : ℕ) (A : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2)
    (hx : x ∈ A) (hA : 4 * A.card ≤ 2 ^ k) :
    4 * (univ.filter fun M : Matrix (Fin k) (Fin n) (ZMod 2) =>
      ¬ Describes (fun v w => guessCheck A (fun z => M.mulVec z) v w) (M.mulVec x) x).card
      ≤ Fintype.card (Matrix (Fin k) (Fin n) (ZMod 2)) := by
  exact language_compression_core (fun (M : Matrix (Fin k) (Fin n) (ZMod 2)) z => M.mulVec z)
    A x hx k (fun y hy => linear_collision k n x y hy) hA

end Linear

section Lifted

/-- The number of `r ∈ {0,1}^ℓ` with `c (y ∘ r) ≤ s + ℓ`. -/
def goodCount (c : List Bool → ℕ) (ℓ : ℕ) (y : List Bool) (s : ℤ) : ℕ :=
  (univ.filter fun r : Fin ℓ → Bool => ((c (y ++ List.ofFn r) : ℕ) : ℤ) ≤ s + ℓ).card

/-- `LeC c ℓ γ y s` says `ℓ-c_γ(y) ≤ s` in the paper's Definition 35 (with `nK^t` replaced by an
arbitrary `c`): at least a `γ` fraction of `r ∈ {0,1}^ℓ` have `c (y ∘ r) ≤ s + ℓ`. -/
def LeC (c : List Bool → ℕ) (ℓ : ℕ) (γ : ℚ) (y : List Bool) (s : ℤ) : Prop :=
  γ * 2 ^ ℓ ≤ (goodCount c ℓ y s : ℚ)

instance (c : List Bool → ℕ) (ℓ : ℕ) (γ : ℚ) (y : List Bool) (s : ℤ) :
    Decidable (LeC c ℓ γ y s) := by
  unfold LeC
  infer_instance

/-- `LeC` is upward closed in `s`, so `ℓ-c_γ(y)` is the least `s` with `LeC c ℓ γ y s`. -/
theorem LeC_mono {c : List Bool → ℕ} {ℓ : ℕ} {γ : ℚ} {y : List Bool} {s s' : ℤ} (hs : s ≤ s')
    (h : LeC c ℓ γ y s) : LeC c ℓ γ y s' := by
  unfold LeC goodCount at *
  refine le_trans h ?_
  have hsub : (univ.filter fun r : Fin ℓ → Bool => ((c (y ++ List.ofFn r) : ℕ) : ℤ) ≤ s + ℓ) ⊆
      (univ.filter fun r : Fin ℓ → Bool => ((c (y ++ List.ofFn r) : ℕ) : ℤ) ≤ s' + ℓ) := by
    intro r hr
    have hr' := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
  exact_mod_cast card_le_card hsub

theorem append_inj {m ℓ : ℕ} :
    Function.Injective (fun p : (Fin m → Bool) × (Fin ℓ → Bool) => Fin.append p.1 p.2) := by
  intro p q hpq
  simp only at hpq
  have h1 : p.1 = q.1 := by
    funext i
    have := congrFun hpq (Fin.castAdd ℓ i)
    simpa using this
  have h2 : p.2 = q.2 := by
    funext i
    have := congrFun hpq (Fin.natAdd m i)
    simpa using this
  exact Prod.ext h1 h2

/-- Lemma 43, threshold form: if for at least a `1 - α` fraction of `w ∈ {0,1}^m` one has
`ℓ-c_γ(x ∘ w) ≤ s`, then `(ℓ + m)-c_{γ-α}(x) ≤ s - m`. -/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp353/lean/HLOCore.lean · wm__gh_jkivilin_7dab2b26_1
theorem lemma43_threshold (c : List Bool → ℕ) (x : List Bool) (m ℓ : ℕ) (s : ℤ) (α γ : ℚ)
    (hα : 0 ≤ α) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hG : (1 - α) * 2 ^ m ≤
      ((univ.filter fun w : Fin m → Bool => LeC c ℓ γ (x ++ List.ofFn w) s).card : ℚ)) :
    LeC c (m + ℓ) (γ - α) x (s - m) := by
  classical
  set G := univ.filter fun w : Fin m → Bool => LeC c ℓ γ (x ++ List.ofFn w) s
  set P := univ.filter fun p : (Fin m → Bool) × (Fin ℓ → Bool) =>
    ((c (x ++ List.ofFn p.1 ++ List.ofFn p.2) : ℕ) : ℤ) ≤ s + ℓ
  -- pairs (w, r) embed into strings of length m + ℓ
  have hPle : P.card ≤ goodCount c (m + ℓ) x (s - m) := by
    unfold goodCount
    refine card_le_card_of_injOn (fun p => Fin.append p.1 p.2) ?_ (append_inj.injOn)
    intro p hp
    have hp' := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [List.ofFn_fin_append, ← List.append_assoc]
    push_cast
    linarith
  -- count pairs by their first coordinate
  have hPsum : (P.card : ℚ) = ∑ w : Fin m → Bool, (goodCount c ℓ (x ++ List.ofFn w) s : ℚ) := by
    have : P.card = ∑ w : Fin m → Bool, goodCount c ℓ (x ++ List.ofFn w) s := by
      unfold goodCount
      rw [card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl (fun w _ => ?_)
      rw [card_filter]
    exact_mod_cast this
  have hGsum : (G.card : ℚ) * (γ * 2 ^ ℓ) ≤
      ∑ w : Fin m → Bool, (goodCount c ℓ (x ++ List.ofFn w) s : ℚ) := by
    calc (G.card : ℚ) * (γ * 2 ^ ℓ) = ∑ _w ∈ G, γ * 2 ^ ℓ := by simp
      _ ≤ ∑ w ∈ G, (goodCount c ℓ (x ++ List.ofFn w) s : ℚ) :=
          sum_le_sum (fun w hw => (mem_filter.mp hw).2)
      _ ≤ ∑ w : Fin m → Bool, (goodCount c ℓ (x ++ List.ofFn w) s : ℚ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hpow : (0 : ℚ) ≤ 2 ^ m * 2 ^ ℓ := by positivity
  have hstep : (γ - α) * 2 ^ (m + ℓ) ≤ ((1 - α) * 2 ^ m) * (γ * 2 ^ ℓ) := by
    rw [pow_add]
    have : (γ - α) ≤ (1 - α) * γ := by nlinarith
    nlinarith
  have hmul : ((1 - α) * 2 ^ m) * (γ * 2 ^ ℓ) ≤ (G.card : ℚ) * (γ * 2 ^ ℓ) :=
    mul_le_mul_of_nonneg_right hG (by positivity)
  unfold LeC
  calc (γ - α) * 2 ^ (m + ℓ) ≤ (G.card : ℚ) * (γ * 2 ^ ℓ) := le_trans hstep hmul
    _ ≤ (P.card : ℚ) := by rw [hPsum]; exact hGsum
    _ ≤ (goodCount c (m + ℓ) x (s - m) : ℚ) := by exact_mod_cast hPle

/-- Lemma 43 in the paper's form: if `(ℓ + m)-c_{γ-α}(x) > s - m`, then more than an `α` fraction
of `w ∈ {0,1}^m` have `ℓ-c_γ(x ∘ w) > s`. With `s = (ℓ + m)-c_{γ-α}(x) + m - 1` this reads
`Pr_w[ℓ-c_γ(x ∘ w) ≥ (ℓ + m)-c_{γ-α}(x) + m] > α`. -/
theorem lemma43 (c : List Bool → ℕ) (x : List Bool) (m ℓ : ℕ) (s : ℤ) (α γ : ℚ)
    (hα : 0 ≤ α) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hnot : ¬ LeC c (m + ℓ) (γ - α) x (s - m)) :
    α * 2 ^ m <
      ((univ.filter fun w : Fin m → Bool => ¬ LeC c ℓ γ (x ++ List.ofFn w) s).card : ℚ) := by
  classical
  have hlt : ((univ.filter fun w : Fin m → Bool => LeC c ℓ γ (x ++ List.ofFn w) s).card : ℚ) <
      (1 - α) * 2 ^ m := by
    by_contra hge
    push Not at hge
    exact hnot (lemma43_threshold c x m ℓ s α γ hα hγ0 hγ1 hge)
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Bool)))
    (fun w => LeC c ℓ γ (x ++ List.ofFn w) s)
  have hcard : ((univ : Finset (Fin m → Bool)).card : ℚ) = 2 ^ m := by
    simp
  have htotq : ((univ.filter fun w : Fin m → Bool => LeC c ℓ γ (x ++ List.ofFn w) s).card : ℚ) +
      ((univ.filter fun w : Fin m → Bool => ¬ LeC c ℓ γ (x ++ List.ofFn w) s).card : ℚ) =
      2 ^ m := by
    rw [← hcard]
    exact_mod_cast htot
  linarith

/-- Lemma 36 from a counting hypothesis (as given by `card_described_le` when `c` is the least
description length and there are fewer than `2^(L+1)` descriptions of length at most `L`):
`ℓ-c_γ(x) ≤ s` forces `γ ≤ 2^(s+1)` in the form `γ 2^ℓ ≤ 2^((s+ℓ).toNat + 1)`. -/
theorem lemma36_bound (c : List Bool → ℕ)
    (hcount : ∀ (L : ℕ) (T : Finset (List Bool)), (T.filter fun z => c z ≤ L).card ≤ 2 ^ (L + 1))
    (ℓ : ℕ) (γ : ℚ) (x : List Bool) (s : ℤ) (h : LeC c ℓ γ x s) :
    γ * 2 ^ ℓ ≤ 2 ^ ((s + ℓ).toNat + 1) := by
  classical
  unfold LeC goodCount at h
  refine le_trans h ?_
  have himg : (univ.filter fun r : Fin ℓ → Bool => ((c (x ++ List.ofFn r) : ℕ) : ℤ) ≤ s + ℓ).card
      ≤ ((univ.image fun r : Fin ℓ → Bool => x ++ List.ofFn r).filter
          fun z => c z ≤ (s + ℓ).toNat).card := by
    refine card_le_card_of_injOn (fun r => x ++ List.ofFn r) ?_ ?_
    · intro r hr
      have hr' := (mem_filter.mp hr).2
      refine mem_filter.mpr ⟨mem_image.mpr ⟨r, mem_univ _, rfl⟩, ?_⟩
      show c (x ++ List.ofFn r) ≤ (s + ℓ).toNat
      omega
    · intro r _ r' _ hrr
      have h1 : List.ofFn r = List.ofFn r' := List.append_cancel_left hrr
      exact List.ofFn_injective h1
  have := le_trans himg (hcount ((s + ℓ).toNat) _)
  exact_mod_cast this

end Lifted

/-- The averaging step in the proof of Lemma 47: if `a 0 - a n ≤ 2 n` with `n > 0`, some
consecutive drop is at most `2`. -/
theorem telescope (a : ℕ → ℤ) (n : ℕ) (hn : 0 < n) (h : a 0 - a n ≤ 2 * n) :
    ∃ i < n, a i - a (i + 1) ≤ 2 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ j ≤ n, 3 * (j : ℤ) ≤ a 0 - a j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hcon j (by omega)
      have h2 := ih (by omega)
      push_cast
      linarith
  have := key n le_rfl
  omega

end HLO353

#print axioms HLO353.describes_unique
#print axioms HLO353.card_described_le
#print axioms HLO353.guessCheck_describes
#print axioms HLO353.hash_isolation
#print axioms HLO353.language_compression_core
#print axioms HLO353.LeC_mono
#print axioms HLO353.lemma43_threshold
#print axioms HLO353.lemma43
#print axioms HLO353.lemma36_bound
#print axioms HLO353.telescope
#print axioms HLO353.linear_collision
#print axioms HLO353.language_compression_linear

-- End of pathfinding/sp353/lean/HLOCore.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_7dab2b26
