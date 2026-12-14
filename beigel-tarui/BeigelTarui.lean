import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

/-
  beigel-tarui/BeigelTarui.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_5392a172.
-/

/-!
# Side project 84: the conversion on the house circuits

The body of `BT.lean` (Mathlib only), then the part that mentions `Circuit`.
-/

namespace SP84


/-! ## Amplification -/

/-- Toda's polynomial. -/
def Q (x : ℤ) : ℤ := 3 * x ^ 2 - 2 * x ^ 3

theorem Q_zero (m x : ℤ) (h : m ∣ x) : m ^ 2 ∣ Q x := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k ^ 2 * (3 - 2 * (m * k)), by unfold Q; ring⟩

theorem Q_one (m x : ℤ) (h : m ∣ x - 1) : m ^ 2 ∣ Q x - 1 := by
  obtain ⟨k, hk⟩ := h
  have hx : x = m * k + 1 := by linarith
  subst hx
  exact ⟨-(k ^ 2 * (2 * (m * k + 1) + 1)), by unfold Q; ring⟩

/-- `Q` iterated `t` times. -/
def Qt : ℕ → ℤ → ℤ
  | 0, x => x
  | t + 1, x => Q (Qt t x)

/-- Iterated amplification: 0 and 1 modulo `m` become 0 and 1 modulo `m^(2^t)`. -/
theorem amplify (m x : ℤ) : ∀ t : ℕ,
    (m ∣ x → m ^ (2 ^ t) ∣ Qt t x) ∧ (m ∣ x - 1 → m ^ (2 ^ t) ∣ Qt t x - 1) := by
  intro t
  induction t with
  | zero => simp [Qt]
  | succ t ih =>
    have e : m ^ (2 ^ (t + 1)) = (m ^ (2 ^ t)) ^ 2 := by rw [← pow_mul, pow_succ]
    constructor
    · intro h
      rw [e]
      exact Q_zero _ _ (ih.1 h)
    · intro h
      rw [e]
      exact Q_one _ _ (ih.2 h)

/-! ## Divisibility by a prime as a polynomial -/

/-- Fermat: `1 - c^(q-1)` is `1` modulo `q` when `q` divides `c`, and `0` otherwise. -/
theorem fermat_ind (q : ℕ) (hq : q.Prime) (c : ℤ) :
    ((q : ℤ) ∣ c → (q : ℤ) ∣ (1 - c ^ (q - 1)) - 1) ∧
      (¬ (q : ℤ) ∣ c → (q : ℤ) ∣ (1 - c ^ (q - 1))) := by
  have : Fact q.Prime := ⟨hq⟩
  constructor
  · intro h
    have h1 : (q : ℤ) ∣ c ^ (q - 1) :=
      dvd_pow h (Nat.sub_ne_zero_of_lt hq.one_lt)
    have e : (1 - c ^ (q - 1)) - 1 = -(c ^ (q - 1)) := by ring
    rw [e]
    exact (dvd_neg).mpr h1
  · intro h
    have hc : (c : ZMod q) ≠ 0 := by
      intro h0
      exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp h0)
    have h1 : (c : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [h1, sub_self]

/-- The amplified indicator: `Qt t (1 - c^(q-1))` is `1` modulo `q^(2^t)` when `q` divides
`c`, and `0` otherwise. -/
theorem mod_ind (q : ℕ) (hq : q.Prime) (c : ℤ) (t : ℕ) :
    ((q : ℤ) ∣ c → (q : ℤ) ^ (2 ^ t) ∣ Qt t (1 - c ^ (q - 1)) - 1) ∧
      (¬ (q : ℤ) ∣ c → (q : ℤ) ^ (2 ^ t) ∣ Qt t (1 - c ^ (q - 1))) :=
  ⟨fun h => (amplify _ _ t).2 ((fermat_ind q hq c).1 h),
    fun h => (amplify _ _ t).1 ((fermat_ind q hq c).2 h)⟩

/-! ## The hash counts -/

section hash

variable {w : ℕ}

/-- The vectors orthogonal to `t`. -/
def orth (t : Fin w → ZMod 2) : Finset (Fin w → ZMod 2) :=
  Finset.univ.filter (fun a => ∑ i, a i * t i = 0)

/-- A nonzero vector is orthogonal to exactly half of the vectors. -/
theorem orth_card (t : Fin w → ZMod 2) (ht : t ≠ 0) : 2 * (orth t).card = 2 ^ w := by
  obtain ⟨i0, hi0⟩ : ∃ i, t i ≠ 0 := by
    by_contra h
    push Not at h
    exact ht (funext h)
  have ht1 : t i0 = 1 := by
    have : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
    exact this _ hi0
  let φ : (Fin w → ZMod 2) → (Fin w → ZMod 2) := fun a => Function.update a i0 (a i0 + 1)
  have hφ : ∀ a, ∑ i, φ a i * t i = ∑ i, a i * t i + 1 := by
    intro a
    have e : ∀ i, φ a i * t i = a i * t i + (if i = i0 then 1 else 0) := by
      intro i
      by_cases h : i = i0
      · subst h
        simp [φ, ht1]
      · simp [φ, h]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hφφ : ∀ a, φ (φ a) = a := by
    intro a
    funext i
    by_cases h : i = i0
    · subst h
      have : ∀ u : ZMod 2, u + 1 + 1 = u := by decide
      simp [φ, this]
    · simp [φ, Function.update_of_ne h]
  have h1 : (orth t).card ≤ (Finset.univ \ orth t).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      have ha' : ∑ i, a i * t i = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩)
      have := (Finset.mem_filter.mp hm).2
      rw [hφ, ha', zero_add] at this
      exact one_ne_zero this
    · intro a _ b _ h
      have := congrArg φ h
      rwa [hφφ, hφφ] at this
  have h2 : (Finset.univ \ orth t).card ≤ (orth t).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      have ha' : ¬ ∑ i, a i * t i = 0 := fun h0 =>
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have hv : ∑ i, a i * t i = 1 := by
        have : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
        exact this _ ha'
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [hφ, hv]
      decide
    · intro a _ b _ h
      have := congrArg φ h
      rwa [hφφ, hφφ] at this
  have htot : (Finset.univ \ orth t).card + (orth t).card = 2 ^ w := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  omega

/-- Two distinct nonzero vectors are both orthogonal to exactly a quarter of the vectors. -/
theorem orth_pair_card (t t' : Fin w → ZMod 2) (ht : t ≠ 0) (ht' : t' ≠ 0) (hne : t ≠ t') :
    4 * (orth t ∩ orth t').card = 2 ^ w := by
  have hs : t + t' ≠ 0 := by
    intro h
    apply hne
    funext i
    have hi := congrFun h i
    have : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
    exact this _ _ hi
  have key : ∀ a : Fin w → ZMod 2,
      (if a ∈ orth t then 1 else 0) + (if a ∈ orth t' then 1 else 0)
        + (if a ∈ orth (t + t') then 1 else 0)
        = 1 + 2 * (if a ∈ orth t ∩ orth t' then 1 else 0) := by
    intro a
    have e3 : ∑ i, a i * (t + t') i = ∑ i, a i * t i + ∑ i, a i * t' i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_add]
    simp only [orth, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, e3]
    generalize ∑ i, a i * t i = u
    generalize ∑ i, a i * t' i = v
    revert u v
    decide
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin w → ZMod 2))) rfl
    (fun a _ => key a)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul, mul_one, ← Finset.mul_sum, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at hsum
  have h1 := orth_card t ht
  have h2 := orth_card t' ht'
  have h3 := orth_card (t + t') hs
  omega

end hash

/-! ## Isolation (Valiant-Vazirani) with a random 0/1 matrix -/

section isolate

variable {w : ℕ}

/-- The matrices with `j` rows all of whose rows are orthogonal to `t`: the vector `t`
survives the hash. -/
def surv (j : ℕ) (t : Fin w → ZMod 2) : Finset (Fin j → Fin w → ZMod 2) :=
  Fintype.piFinset (fun _ : Fin j => orth t)

theorem surv_card (j : ℕ) (t : Fin w → ZMod 2) (ht : t ≠ 0) :
    2 ^ j * (surv j t).card = (2 ^ w) ^ j := by
  unfold surv
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow,
    orth_card t ht]

theorem surv_pair_card (j : ℕ) (t t' : Fin w → ZMod 2) (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hne : t ≠ t') : 4 ^ j * (surv j t ∩ surv j t').card = (2 ^ w) ^ j := by
  have e : surv j t ∩ surv j t' = Fintype.piFinset (fun _ : Fin j => orth t ∩ orth t') := by
    ext A
    simp only [surv, Finset.mem_inter, Fintype.mem_piFinset]
    exact ⟨fun h l => ⟨h.1 l, h.2 l⟩, fun h => ⟨fun l => (h l).1, fun l => (h l).2⟩⟩
  rw [e, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow,
    orth_pair_card t t' ht ht' hne]

/-- For a set `T` of nonzero vectors with `2^j / 4 ≤ |T| ≤ 2^j / 2`, at least an eighth of
the matrices with `j` rows leave exactly one survivor in `T`. -/
theorem isolate (T : Finset (Fin w → ZMod 2)) (hT : ∀ t ∈ T, t ≠ 0) (j : ℕ)
    (h1 : 2 ^ j ≤ 4 * T.card) (h2 : 2 * T.card ≤ 2 ^ j) :
    (2 ^ w) ^ j ≤ 8 * (Finset.univ.filter (fun A : Fin j → Fin w → ZMod 2 =>
      (T.filter (fun t => A ∈ surv j t)).card = 1)).card := by
  classical
  set Good := Finset.univ.filter (fun A : Fin j → Fin w → ZMod 2 =>
    (T.filter (fun t => A ∈ surv j t)).card = 1) with hGood
  let E : (Fin w → ZMod 2) → Finset (Fin j → Fin w → ZMod 2) :=
    fun t => surv j t \ (T.erase t).biUnion (fun t' => surv j t ∩ surv j t')
  have hE : ∀ t ∈ T, ∀ A ∈ E t, T.filter (fun t' => A ∈ surv j t') = {t} := by
    intro t ht A hA
    obtain ⟨hA1, hA2⟩ := Finset.mem_sdiff.mp hA
    ext t'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ht', hs⟩
      by_contra hne
      exact hA2 (Finset.mem_biUnion.mpr ⟨t', Finset.mem_erase.mpr ⟨hne, ht'⟩,
        Finset.mem_inter.mpr ⟨hA1, hs⟩⟩)
    · rintro rfl
      exact ⟨ht, hA1⟩
  have hsub : T.biUnion E ⊆ Good := by
    intro A hA
    obtain ⟨t, ht, hAt⟩ := Finset.mem_biUnion.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hE t ht A hAt, Finset.card_singleton]
  have hdisj : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (E t) (E t') := by
    intro t ht t' ht' hne
    rw [Finset.disjoint_left]
    intro A hA hA'
    have e1 := hE t ht A hA
    have e2 := hE t' ht' A hA'
    rw [e1] at e2
    exact hne (Finset.singleton_injective e2)
  have hcard : ∑ t ∈ T, (E t).card ≤ Good.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  -- the two exact counts
-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_1
  obtain ⟨zc, hzc⟩ : ∃ zc, ∀ t ∈ T, (surv j t).card = zc ∧ 2 ^ j * zc = (2 ^ w) ^ j := by
    rcases T.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
    · exact ⟨0, fun t ht => by rw [h] at ht; simp at ht⟩
    · refine ⟨(surv j t0).card, fun t ht => ⟨?_, surv_card j t0 (hT t0 ht0)⟩⟩
      have a := surv_card j t (hT t ht)
      have b := surv_card j t0 (hT t0 ht0)
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by norm_num)) (a.trans b.symm)
  have hpos : 0 < 4 ^ j := Nat.pow_pos (by norm_num)
  have hEt : ∀ t ∈ T, 4 ^ j * (surv j t).card
      ≤ 4 ^ j * (E t).card + (T.card - 1) * (2 ^ w) ^ j := by
    intro t ht
    have hle : (surv j t).card ≤ (E t).card
        + ((T.erase t).biUnion (fun t' => surv j t ∩ surv j t')).card := by
      have := Finset.le_card_sdiff ((T.erase t).biUnion (fun t' => surv j t ∩ surv j t'))
        (surv j t)
      show (surv j t).card ≤ (surv j t \ _).card + _
      omega
    have hU : 4 ^ j * ((T.erase t).biUnion (fun t' => surv j t ∩ surv j t')).card
        ≤ (T.card - 1) * (2 ^ w) ^ j := by
      calc 4 ^ j * ((T.erase t).biUnion (fun t' => surv j t ∩ surv j t')).card
          ≤ 4 ^ j * ∑ t' ∈ T.erase t, (surv j t ∩ surv j t').card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ t' ∈ T.erase t, 4 ^ j * (surv j t ∩ surv j t').card := Finset.mul_sum _ _ _
        _ = ∑ _t' ∈ T.erase t, (2 ^ w) ^ j :=
            Finset.sum_congr rfl (fun t' ht' => surv_pair_card j t t' (hT t ht)
              (hT t' (Finset.mem_of_mem_erase ht')) (Finset.ne_of_mem_erase ht').symm)
        _ = (T.card - 1) * (2 ^ w) ^ j := by
            rw [Finset.sum_const, Finset.card_erase_of_mem ht, smul_eq_mul]
    calc 4 ^ j * (surv j t).card
        ≤ 4 ^ j * ((E t).card + ((T.erase t).biUnion (fun t' => surv j t ∩ surv j t')).card) :=
          Nat.mul_le_mul_left _ hle
      _ = 4 ^ j * (E t).card + 4 ^ j * ((T.erase t).biUnion
            (fun t' => surv j t ∩ surv j t')).card := Nat.mul_add _ _ _
      _ ≤ 4 ^ j * (E t).card + (T.card - 1) * (2 ^ w) ^ j := Nat.add_le_add_left hU _
  -- sum over T
  have hsum : T.card * (2 ^ j * (2 ^ w) ^ j)
      ≤ 4 ^ j * Good.card + T.card * ((T.card - 1) * (2 ^ w) ^ j) := by
    have e4 : (4 : ℕ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    have hs := Finset.sum_le_sum hEt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
    have hr : ∑ t ∈ T, 4 ^ j * (E t).card = 4 ^ j * ∑ t ∈ T, (E t).card :=
      (Finset.mul_sum _ _ _).symm
    have hl : ∑ t ∈ T, 4 ^ j * (surv j t).card = T.card * (2 ^ j * (2 ^ w) ^ j) := by
      rw [Finset.sum_congr rfl (fun t ht => by rw [(hzc t ht).1]), Finset.sum_const, smul_eq_mul]
      rcases T.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
      · rw [h]; simp
      · rw [e4, Nat.mul_assoc, (hzc t0 ht0).2]
    rw [hl, hr] at hs
    exact hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcard) _)
  -- arithmetic
  generalize (2 ^ w) ^ j = P at hsum ⊢
  generalize Good.card = G at hsum ⊢
  have e4 : (4 : ℕ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  rw [e4] at hsum hpos
  generalize 2 ^ j = J at hsum h1 h2 hpos
  generalize T.card = n at hsum h1 h2
  obtain ⟨m, rfl⟩ : ∃ m, J = n + m := ⟨J - n, by omega⟩
  have hnm : n * m * P ≤ (n + m) * (n + m) * G := by
    have h3 : n * ((n - 1) * P) ≤ n * (n * P) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have h4 : n * ((n + m) * P) = n * (n * P) + n * m * P := by ring
    omega
  have h5 : (n + m) * (n + m) ≤ 8 * (n * m) := by
    have a : n + m ≤ 4 * n := h1
    have b : n + m ≤ 2 * m := by omega
    calc (n + m) * (n + m) ≤ (4 * n) * (2 * m) := Nat.mul_le_mul a b
      _ = 8 * (n * m) := by ring
  have h6 : (n + m) * (n + m) * P ≤ (n + m) * (n + m) * (8 * G) :=
    calc (n + m) * (n + m) * P ≤ 8 * (n * m) * P := Nat.mul_le_mul_right _ h5
      _ = 8 * (n * m * P) := by ring
      _ ≤ 8 * ((n + m) * (n + m) * G) := Nat.mul_le_mul_left _ hnm
      _ = (n + m) * (n + m) * (8 * G) := by ring
  exact Nat.le_of_mul_le_mul_left h6 hpos

end isolate

/-- A form over the wires `ι`: coefficients and monomials. -/
abbrev Form (ι : Type) := List (ℤ × List ι)

variable {ι κ : Type}

private theorem wm__gh_jkivilin_5392a172_1 : True := trivial

theorem ifp {c : Prop} [Decidable c] {β : Sort _} (a b : β) (h : c) : (if c then a else b) = a := by
  simp [h]
theorem ifn {c : Prop} [Decidable c] {β : Sort _} (a b : β) (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- A monomial is true when all its wires are. -/
def monTrue (u : ι → Bool) (l : List ι) : Bool := l.all u

/-- The value of a form at an assignment of the wires. -/
def Form.val (F : Form ι) (u : ι → Bool) : ℤ :=
  (F.map (fun p => if monTrue u p.2 = true then p.1 else 0)).sum

/-- The sum of the absolute values of the coefficients. -/
def Form.norm (F : Form ι) : ℕ := (F.map (fun p => p.1.natAbs)).sum

def Form.smul (c : ℤ) (F : Form ι) : Form ι := F.map (fun p => (c * p.1, p.2))

def Form.mul (F G : Form ι) : Form ι :=
  F.flatMap (fun p => G.map (fun r => (p.1 * r.1, p.2 ++ r.2)))

def Form.one : Form ι := [(1, [])]

def Form.var (i : ι) : Form ι := [(1, [i])]

/-- The product of a list of forms. -/
def prodF : List (Form ι) → Form ι
  | [] => Form.one
  | F :: l => Form.mul F (prodF l)

theorem val_nil (u : ι → Bool) : Form.val ([] : Form ι) u = 0 := rfl

theorem val_cons (p : ℤ × List ι) (F : Form ι) (u : ι → Bool) :
    Form.val (p :: F) u = (if monTrue u p.2 = true then p.1 else 0) + Form.val F u := by
  unfold Form.val
  rw [List.map_cons, List.sum_cons]

theorem val_append (F G : Form ι) (u : ι → Bool) :
    Form.val (F ++ G) u = Form.val F u + Form.val G u := by
  unfold Form.val
  rw [List.map_append, List.sum_append]

theorem val_smul (c : ℤ) (F : Form ι) (u : ι → Bool) :
    Form.val (Form.smul c F) u = c * Form.val F u := by
  induction F with
  | nil => simp [Form.smul, Form.val]
  | cons p F ih =>
    have e : Form.smul c (p :: F) = (c * p.1, p.2) :: Form.smul c F := rfl
    rw [e, val_cons, val_cons, ih, mul_add]
    split <;> simp

theorem val_mapMul (p : ℤ × List ι) (G : Form ι) (u : ι → Bool) :
    Form.val (G.map (fun r => (p.1 * r.1, p.2 ++ r.2))) u
      = (if monTrue u p.2 = true then p.1 else 0) * Form.val G u := by
  induction G with
  | nil => simp [Form.val]
  | cons r G ihG =>
    rw [List.map_cons, val_cons, val_cons, ihG, mul_add]
    congr 1
    unfold monTrue
    rw [List.all_append]
    cases h1 : p.2.all u <;> cases h2 : r.2.all u <;> simp

theorem val_mul (F G : Form ι) (u : ι → Bool) :
    Form.val (Form.mul F G) u = Form.val F u * Form.val G u := by
  induction F with
  | nil => simp [Form.mul, Form.val]
  | cons p F ih =>
    have e : Form.mul (p :: F) G = G.map (fun r => (p.1 * r.1, p.2 ++ r.2)) ++ Form.mul F G := rfl
    rw [e, val_append, ih, val_cons, add_mul, val_mapMul]

theorem val_one (u : ι → Bool) : Form.val (Form.one : Form ι) u = 1 := by
  simp [Form.one, Form.val, monTrue]

theorem val_var (i : ι) (u : ι → Bool) :
    Form.val (Form.var i) u = if u i = true then 1 else 0 := by
  simp [Form.var, Form.val, monTrue]

theorem norm_nil : Form.norm ([] : Form ι) = 0 := rfl

theorem norm_cons (p : ℤ × List ι) (F : Form ι) :
    Form.norm (p :: F) = p.1.natAbs + Form.norm F := by
  unfold Form.norm
  rw [List.map_cons, List.sum_cons]

theorem norm_append (F G : Form ι) : Form.norm (F ++ G) = Form.norm F + Form.norm G := by
  unfold Form.norm
  rw [List.map_append, List.sum_append]

theorem norm_smul (c : ℤ) (F : Form ι) : Form.norm (Form.smul c F) = c.natAbs * Form.norm F := by
  induction F with
  | nil => simp [Form.smul, Form.norm]
  | cons p F ih =>
    have e : Form.smul c (p :: F) = (c * p.1, p.2) :: Form.smul c F := rfl
    rw [e, norm_cons, norm_cons, ih, Int.natAbs_mul, Nat.mul_add]

theorem norm_mapMul (p : ℤ × List ι) (G : Form ι) :
    Form.norm (G.map (fun r => (p.1 * r.1, p.2 ++ r.2))) = p.1.natAbs * Form.norm G := by
  induction G with
  | nil => simp [Form.norm]
  | cons r G ihG =>
    rw [List.map_cons, norm_cons, norm_cons, ihG, Int.natAbs_mul, Nat.mul_add]

theorem norm_mul (F G : Form ι) : Form.norm (Form.mul F G) = Form.norm F * Form.norm G := by
  induction F with
  | nil => simp [Form.mul, Form.norm]
  | cons p F ih =>
    have e : Form.mul (p :: F) G = G.map (fun r => (p.1 * r.1, p.2 ++ r.2)) ++ Form.mul F G := rfl
    rw [e, norm_append, ih, norm_cons, Nat.add_mul, norm_mapMul]

theorem norm_one : Form.norm (Form.one : Form ι) = 1 := by simp [Form.one, Form.norm]

theorem norm_var (i : ι) : Form.norm (Form.var i) = 1 := by simp [Form.var, Form.norm]

theorem abs_val_le (F : Form ι) (u : ι → Bool) : (Form.val F u).natAbs ≤ Form.norm F := by
  induction F with
  | nil => simp [Form.val, Form.norm]
  | cons p F ih =>
    rw [val_cons, norm_cons]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ih)
    split <;> simp

/-- Every monomial has at most `D` wires. -/
def Form.degLe (F : Form ι) (D : ℕ) : Prop := ∀ p ∈ F, p.2.length ≤ D

theorem degLe_mul (F G : Form ι) (D E : ℕ) (hF : F.degLe D) (hG : G.degLe E) :
    (Form.mul F G).degLe (D + E) := by
  intro q hq
  unfold Form.mul at hq
  obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
  rw [List.length_append]
  exact Nat.add_le_add (hF p hp) (hG r hr)

theorem length_mul (F G : Form ι) : (Form.mul F G).length = F.length * G.length := by
  induction F with
  | nil => simp [Form.mul]
  | cons p F ih =>
    have e : Form.mul (p :: F) G = G.map (fun r => (p.1 * r.1, p.2 ++ r.2)) ++ Form.mul F G := rfl
    rw [e, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-! ## Products of lists of forms -/

theorem val_prodF (l : List (Form ι)) (u : ι → Bool) :
    Form.val (prodF l) u = (l.map (fun F => Form.val F u)).prod := by
  induction l with
  | nil => exact val_one u
  | cons F l ih => rw [prodF, val_mul, ih, List.map_cons, List.prod_cons]

theorem norm_prodF (l : List (Form ι)) (B : ℕ) (h : ∀ F ∈ l, Form.norm F ≤ B) :
    Form.norm (prodF l) ≤ B ^ l.length := by
  induction l with
  | nil => rw [prodF, norm_one]; simp
  | cons F l ih =>
    rw [prodF, norm_mul, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h F List.mem_cons_self) (ih (fun G hG => h G (List.mem_cons_of_mem _ hG)))

theorem degLe_prodF (l : List (Form ι)) (E : ℕ) (h : ∀ F ∈ l, F.degLe E) :
    (prodF l).degLe (l.length * E) := by
  induction l with
  | nil =>
    intro p hp
    simp [prodF, Form.one] at hp
    rw [hp]; simp
  | cons F l ih =>
    rw [prodF, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact degLe_mul _ _ _ _ (h F List.mem_cons_self)
      (ih (fun G hG => h G (List.mem_cons_of_mem _ hG)))

theorem length_prodF (l : List (Form ι)) (Lb : ℕ) (h : ∀ F ∈ l, F.length ≤ Lb) :
-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_2
    (prodF l).length ≤ Lb ^ l.length := by
  induction l with
  | nil => simp [prodF, Form.one]
  | cons F l ih =>
    rw [prodF, length_mul, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h F List.mem_cons_self) (ih (fun G hG => h G (List.mem_cons_of_mem _ hG)))

/-! ## Substitution -/

/-- Replace every wire by a form. -/
def substF (ρ : ι → Form κ) (F : Form ι) : Form κ :=
  F.flatMap (fun p => Form.smul p.1 (prodF (p.2.map ρ)))

private theorem wm__gh_jkivilin_5392a172_2 : True := trivial

theorem substF_cons (ρ : ι → Form κ) (p : ℤ × List ι) (F : Form ι) :
    substF ρ (p :: F) = Form.smul p.1 (prodF (p.2.map ρ)) ++ substF ρ F := rfl

/-- The value of a product of replacing forms, modulo `M`. -/
theorem prod_congr_mod (M : ℤ) (ρ : ι → Form κ) (u : ι → Bool) (v : κ → Bool) (l : List ι)
    (h : ∀ i ∈ l, M ∣ Form.val (ρ i) v - (if u i = true then 1 else 0)) :
    M ∣ Form.val (prodF (l.map ρ)) v - (if monTrue u l = true then 1 else 0) := by
  induction l with
  | nil => simp [prodF, val_one, monTrue]
  | cons i l ih =>
    have h1 := h i List.mem_cons_self
    have h2 := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [List.map_cons, prodF, val_mul]
    have e : (if monTrue u (i :: l) = true then (1 : ℤ) else 0)
        = (if u i = true then 1 else 0) * (if monTrue u l = true then 1 else 0) := by
      unfold monTrue
      rw [List.all_cons]
      cases u i <;> cases l.all u <;> simp
    rw [e]
    have e2 : Form.val (ρ i) v * Form.val (prodF (l.map ρ)) v
        - (if u i = true then 1 else 0) * (if monTrue u l = true then (1 : ℤ) else 0)
        = (Form.val (ρ i) v - (if u i = true then 1 else 0)) * Form.val (prodF (l.map ρ)) v
          + (if u i = true then 1 else 0)
            * (Form.val (prodF (l.map ρ)) v - (if monTrue u l = true then 1 else 0)) := by ring
    rw [e2]
    exact dvd_add (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_left h2 _)

/-- The substitution step: if every replacing form has the 0/1 value of its wire modulo `M`,
the new form has the value of the old one modulo `M`. -/
theorem val_subst (M : ℤ) (ρ : ι → Form κ) (u : ι → Bool) (v : κ → Bool) (F : Form ι)
    (h : ∀ p ∈ F, ∀ i ∈ p.2, M ∣ Form.val (ρ i) v - (if u i = true then 1 else 0)) :
    M ∣ Form.val (substF ρ F) v - Form.val F u := by
  induction F with
  | nil => simp [substF, Form.val]
  | cons p F ih =>
    rw [substF_cons, val_append, val_smul, val_cons]
    have h1 := prod_congr_mod M ρ u v p.2 (h p List.mem_cons_self)
    have h2 := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have e : p.1 * Form.val (prodF (p.2.map ρ)) v + Form.val (substF ρ F) v
        - ((if monTrue u p.2 = true then p.1 else 0) + Form.val F u)
        = p.1 * (Form.val (prodF (p.2.map ρ)) v - (if monTrue u p.2 = true then 1 else 0))
          + (Form.val (substF ρ F) v - Form.val F u) := by
      split <;> ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_left h1 _) h2

theorem norm_subst (ρ : ι → Form κ) (F : Form ι) (B D : ℕ) (hB : 1 ≤ B) (hD : F.degLe D)
    (hρ : ∀ p ∈ F, ∀ i ∈ p.2, Form.norm (ρ i) ≤ B) :
    Form.norm (substF ρ F) ≤ Form.norm F * B ^ D := by
  induction F with
  | nil => simp [substF, Form.norm]
  | cons p F ih =>
    rw [substF_cons, norm_append, norm_smul, norm_cons, Nat.add_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_)
      (ih (fun r hr => hD r (List.mem_cons_of_mem _ hr))
        (fun r hr => hρ r (List.mem_cons_of_mem _ hr)))
    have h1 := norm_prodF (p.2.map ρ) B (fun G hG => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hG
      exact hρ p List.mem_cons_self i hi)
    rw [List.length_map] at h1
    exact h1.trans (Nat.pow_le_pow_right hB (hD p List.mem_cons_self))

theorem degLe_subst (ρ : ι → Form κ) (F : Form ι) (D E : ℕ) (hD : F.degLe D)
    (hρ : ∀ p ∈ F, ∀ i ∈ p.2, (ρ i).degLe E) : (substF ρ F).degLe (D * E) := by
  intro q hq
  unfold substF at hq
  obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
  unfold Form.smul at hq'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
  have h1 := degLe_prodF (p.2.map ρ) E (fun G hG => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hG
    exact hρ p hp i hi) r hr
  rw [List.length_map] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (hD p hp))

theorem length_subst (ρ : ι → Form κ) (F : Form ι) (Lb D : ℕ) (hL : 1 ≤ Lb) (hD : F.degLe D)
    (hρ : ∀ p ∈ F, ∀ i ∈ p.2, (ρ i).length ≤ Lb) :
    (substF ρ F).length ≤ F.length * Lb ^ D := by
  induction F with
  | nil => simp [substF]
  | cons p F ih =>
    have h0 := ih (fun r hr => hD r (List.mem_cons_of_mem _ hr))
      (fun r hr => hρ r (List.mem_cons_of_mem _ hr))
    have h1 := length_prodF (p.2.map ρ) Lb (fun G hG => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hG
      exact hρ p List.mem_cons_self i hi)
    rw [List.length_map] at h1
    have h2 : (Form.smul p.1 (prodF (p.2.map ρ))).length ≤ Lb ^ D := by
      unfold Form.smul
      rw [List.length_map]
      exact h1.trans (Nat.pow_le_pow_right hL (hD p List.mem_cons_self))
    rw [substF_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add h0 h2)

/-! ## Recovering a small value from its residue -/

/-- The centered residue. -/
def cres (M a : ℤ) : ℤ := if 2 * (a % M) < M then a % M else a % M - M

theorem cres_eq (M a b : ℤ) (hdvd : M ∣ a - b) (hb : 2 * |b| < M) :
    cres M a = b := by
  have hab : a % M = b % M :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  unfold cres
  rw [hab]
  have hb' : |b| < M := by
    have := abs_nonneg b
    omega
  have hb'' := abs_lt.mp hb'
  rcases le_or_gt 0 b with hpos | hneg
  · have e : b % M = b := Int.emod_eq_of_lt hpos hb''.2
    rw [e, ifp _ _ (by rw [abs_of_nonneg hpos] at hb; exact hb)]
  · have e : b % M = b + M := by
      have : (b + M) % M = b + M := Int.emod_eq_of_lt (by omega) (by omega)
      rw [← this, Int.add_emod_right]
    rw [e, ifn _ _ (by rw [abs_of_neg hneg] at hb; omega)]
    ring

/-! ## Arithmetic of forms: sums of wires, powers, `1 - F`, Toda's polynomial -/

section gateforms

variable {ι : Type}

/-- The number of true wires of a list, as a form. -/
def sumVars (I : List ι) : Form ι := I.map (fun i => ((1 : ℤ), [i]))

theorem val_sumVars (I : List ι) (u : ι → Bool) :
    Form.val (sumVars I) u = ((I.filter (fun i => u i)).length : ℤ) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have e : sumVars (i :: I) = (1, [i]) :: sumVars I := rfl
    rw [e, val_cons, ih, List.filter_cons]
    cases h : u i <;> simp [monTrue, h]
    ring

theorem norm_sumVars (I : List ι) : Form.norm (sumVars I) = I.length := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have e : sumVars (i :: I) = (1, [i]) :: sumVars I := rfl
    rw [e, norm_cons, ih, List.length_cons]
    simp
    ring

theorem degLe_sumVars (I : List ι) : (sumVars I).degLe 1 := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  simp

theorem length_sumVars (I : List ι) : (sumVars I).length = I.length := List.length_map _

/-- The power of a form. -/
def Form.pow (F : Form ι) (k : ℕ) : Form ι := prodF (List.replicate k F)

theorem val_pow (F : Form ι) (k : ℕ) (u : ι → Bool) :
    Form.val (Form.pow F k) u = Form.val F u ^ k := by
  unfold Form.pow
  rw [val_prodF, List.map_replicate, List.prod_replicate]

theorem norm_pow (F : Form ι) (k : ℕ) : Form.norm (Form.pow F k) ≤ Form.norm F ^ k := by
  have := norm_prodF (List.replicate k F) (Form.norm F)
    (fun G hG => by rw [List.eq_of_mem_replicate hG])
  rwa [List.length_replicate] at this

theorem degLe_pow (F : Form ι) (k E : ℕ) (h : F.degLe E) : (Form.pow F k).degLe (k * E) := by
  have := degLe_prodF (List.replicate k F) E (fun G hG => by rw [List.eq_of_mem_replicate hG]; exact h)
  rwa [List.length_replicate] at this

theorem length_pow (F : Form ι) (k : ℕ) : (Form.pow F k).length ≤ F.length ^ k := by
  have := length_prodF (List.replicate k F) F.length
    (fun G hG => by rw [List.eq_of_mem_replicate hG])
  rwa [List.length_replicate] at this

/-- `1 - F`. -/
def Form.sub1 (F : Form ι) : Form ι := Form.one ++ Form.smul (-1) F

theorem val_sub1 (F : Form ι) (u : ι → Bool) : Form.val (Form.sub1 F) u = 1 - Form.val F u := by
  unfold Form.sub1
  rw [val_append, val_one, val_smul]
  ring

theorem norm_sub1 (F : Form ι) : Form.norm (Form.sub1 F) = 1 + Form.norm F := by
  unfold Form.sub1
  rw [norm_append, norm_one, norm_smul]
  simp

theorem degLe_smul (c : ℤ) (F : Form ι) (E : ℕ) (h : F.degLe E) : (Form.smul c F).degLe E := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact h r hr

theorem degLe_append (F G : Form ι) (E : ℕ) (hF : F.degLe E) (hG : G.degLe E) :
    (F ++ G).degLe E := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hF p h
  · exact hG p h

theorem degLe_mono (F : Form ι) (D E : ℕ) (h : F.degLe D) (hDE : D ≤ E) : F.degLe E :=
  fun p hp => (h p hp).trans hDE

theorem degLe_sub1 (F : Form ι) (E : ℕ) (h : F.degLe E) : (Form.sub1 F).degLe E := by
  refine degLe_append _ _ _ ?_ (degLe_smul _ _ _ h)
  intro p hp
  simp [Form.one] at hp
  rw [hp]
  exact Nat.zero_le _

theorem length_sub1 (F : Form ι) : (Form.sub1 F).length = 1 + F.length := by
  simp [Form.sub1, Form.one, Form.smul]
  omega

/-- Toda's polynomial on forms: `3 F^2 - 2 F^3`. -/
def QF (F : Form ι) : Form ι :=
  Form.smul 3 (Form.mul F F) ++ Form.smul (-2) (Form.mul F (Form.mul F F))

theorem val_QF (F : Form ι) (u : ι → Bool) : Form.val (QF F) u = Q (Form.val F u) := by
  unfold QF Q
  rw [val_append, val_smul, val_smul, val_mul, val_mul, val_mul]
  ring

theorem norm_QF (F : Form ι) :
    Form.norm (QF F) = 3 * (Form.norm F * Form.norm F)
      + 2 * (Form.norm F * (Form.norm F * Form.norm F)) := by
  unfold QF
  rw [norm_append, norm_smul, norm_smul, norm_mul, norm_mul, norm_mul]
  rfl

theorem degLe_QF (F : Form ι) (E : ℕ) (h : F.degLe E) : (QF F).degLe (3 * E) := by
  unfold QF
  refine degLe_append _ _ _ (degLe_smul _ _ _ (degLe_mono _ (E + E) _ (degLe_mul _ _ _ _ h h)
    (by omega))) (degLe_smul _ _ _ (degLe_mono _ (E + (E + E)) _
      (degLe_mul _ _ _ _ h (degLe_mul _ _ _ _ h h)) (by omega)))

theorem length_QF (F : Form ι) :
-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_3
    (QF F).length = F.length * F.length + F.length * (F.length * F.length) := by
  simp [QF, Form.smul, length_mul]

/-- Toda's polynomial iterated on forms. -/
def QtF : ℕ → Form ι → Form ι
  | 0, F => F
  | t + 1, F => QF (QtF t F)

private theorem wm__gh_jkivilin_5392a172_3 : True := trivial

theorem val_QtF (t : ℕ) (F : Form ι) (u : ι → Bool) :
    Form.val (QtF t F) u = Qt t (Form.val F u) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [QtF, val_QF, ih]; rfl

theorem norm_QtF (t : ℕ) (F : Form ι) :
    5 * Form.norm (QtF t F) ≤ (5 * Form.norm F) ^ 3 ^ t := by
  induction t with
  | zero => simp [QtF]
  | succ t ih =>
    rw [QtF, norm_QF, pow_succ, pow_mul]
    generalize Form.norm (QtF t F) = n at ih ⊢
    generalize (5 * Form.norm F) ^ 3 ^ t = b at ih ⊢
    have h3 : (5 * n) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left ih 3
    refine le_trans ?_ h3
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have h1 : n * n ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h)
      have e : (5 * n) ^ 3 = 125 * (n * (n * n)) := by ring
      rw [e]
      omega

theorem degLe_QtF (t : ℕ) (F : Form ι) (E : ℕ) (h : F.degLe E) : (QtF t F).degLe (3 ^ t * E) := by
  induction t with
  | zero => simpa [QtF] using h
  | succ t ih =>
    rw [QtF, pow_succ, Nat.mul_comm (3 ^ t) 3, Nat.mul_assoc]
    exact degLe_QF _ _ ih

theorem length_QtF (t : ℕ) (F : Form ι) : 2 * (QtF t F).length ≤ (2 * F.length) ^ 3 ^ t := by
  induction t with
  | zero => simp [QtF]
  | succ t ih =>
    rw [QtF, length_QF, pow_succ, pow_mul]
    generalize (QtF t F).length = n at ih ⊢
    generalize (2 * F.length) ^ 3 ^ t = b at ih ⊢
    have h3 : (2 * n) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left ih 3
    refine le_trans ?_ h3
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have h1 : n * n ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h)
      have e : (2 * n) ^ 3 = 8 * (n * (n * n)) := by ring
      rw [e]
      omega

/-- The form of a gate "the number of true inputs is divisible by the prime `q`", with value
0 or 1 modulo `q^(2^t)`. -/
def modForm (q t : ℕ) (I : List ι) : Form ι :=
  QtF t (Form.sub1 (Form.pow (sumVars I) (q - 1)))

theorem val_modForm (q : ℕ) (hq : q.Prime) (t : ℕ) (I : List ι) (u : ι → Bool) :
    ((q : ℤ) ^ (2 ^ t)) ∣ Form.val (modForm q t I) u
      - (if q ∣ (I.filter (fun i => u i)).length then 1 else 0) := by
  unfold modForm
  rw [val_QtF, val_sub1, val_pow, val_sumVars]
  have h := mod_ind q hq ((I.filter (fun i => u i)).length : ℤ) t
  by_cases hd : q ∣ (I.filter (fun i => u i)).length
  · rw [ifp _ _ hd]
    exact h.1 (Int.natCast_dvd_natCast.mpr hd)
  · rw [ifn _ _ hd, sub_zero]
    exact h.2 (fun hc => hd (Int.natCast_dvd_natCast.mp hc))

theorem norm_modForm (q t : ℕ) (I : List ι) :
    Form.norm (modForm q t I) ≤ (5 * (1 + I.length ^ (q - 1))) ^ 3 ^ t := by
  unfold modForm
  have h1 := norm_QtF t (Form.sub1 (Form.pow (sumVars I) (q - 1)))
  have h2 : Form.norm (Form.sub1 (Form.pow (sumVars I) (q - 1))) ≤ 1 + I.length ^ (q - 1) := by
    rw [norm_sub1]
    have := norm_pow (sumVars I) (q - 1)
    rw [norm_sumVars] at this
    omega
  have h3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 h2) (3 ^ t)
  omega

theorem degLe_modForm (q t : ℕ) (I : List ι) : (modForm q t I).degLe (3 ^ t * (q - 1)) := by
  unfold modForm
  have := degLe_pow (sumVars I) (q - 1) 1 (degLe_sumVars I)
  rw [Nat.mul_one] at this
  exact degLe_QtF t _ _ (degLe_sub1 _ _ this)

theorem length_modForm (q t : ℕ) (I : List ι) :
    (modForm q t I).length ≤ (2 * (1 + I.length ^ (q - 1))) ^ 3 ^ t := by
  unfold modForm
  have h1 := length_QtF t (Form.sub1 (Form.pow (sumVars I) (q - 1)))
  have h2 : (Form.sub1 (Form.pow (sumVars I) (q - 1))).length ≤ 1 + I.length ^ (q - 1) := by
    rw [length_sub1]
    have := length_pow (sumVars I) (q - 1)
    rw [length_sumVars] at this
    omega
  have h3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h2) (3 ^ t)
  omega

end gateforms

/-! ## Removing the gates rank by rank

Every wire has a rank; inputs have rank 0, and a wire of rank `ρ ≥ 1` has, for every `t`, a
form over wires of smaller rank with its 0/1 value modulo `q_ρ^(2^t)`. Going down from the
top rank, all wires of one rank are replaced at once, with `t` chosen from the norm of the
current form; `elimσ` undoes the residues. The result is a form over the inputs. -/

section elim

variable {ι : Type}

theorem mem_mul_wire (F G : Form ι) (q : ℤ × List ι) (hq : q ∈ Form.mul F G) (k : ι)
    (hk : k ∈ q.2) : (∃ p ∈ F, k ∈ p.2) ∨ (∃ r ∈ G, k ∈ r.2) := by
  unfold Form.mul at hq
  obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
  rcases List.mem_append.mp hk with h | h
  · exact Or.inl ⟨p, hp, h⟩
  · exact Or.inr ⟨r, hr, h⟩

theorem mem_prodF_wire (l : List (Form ι)) (q : ℤ × List ι) (hq : q ∈ prodF l) (k : ι)
    (hk : k ∈ q.2) : ∃ F ∈ l, ∃ p ∈ F, k ∈ p.2 := by
  induction l generalizing q with
  | nil =>
    simp [prodF, Form.one] at hq
    rw [hq] at hk
    simp at hk
  | cons F l ih =>
    rcases mem_mul_wire F (prodF l) q hq k hk with ⟨p, hp, h⟩ | ⟨r, hr, h⟩
    · exact ⟨F, List.mem_cons_self, p, hp, h⟩
    · obtain ⟨G, hG, p, hp, h'⟩ := ih r hr h
      exact ⟨G, List.mem_cons_of_mem _ hG, p, hp, h'⟩

theorem mem_subst_wire {κ : Type} (ρ : ι → Form κ) (F : Form ι) (q : ℤ × List κ)
    (hq : q ∈ substF ρ F) (k : κ) (hk : k ∈ q.2) :
    ∃ p ∈ F, ∃ i ∈ p.2, ∃ r ∈ ρ i, k ∈ r.2 := by
  unfold substF at hq
  obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
  unfold Form.smul at hq'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq'
  obtain ⟨G, hG, r', hr', h⟩ := mem_prodF_wire (p.2.map ρ) r hr k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hG
  exact ⟨p, hp, i, hi, r', hr', h⟩

/-- The exponent of the amplification for a form of norm `n`: `2^(2^t) > 2 n`. -/
def tOf (n : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 (2 * n + 2))

theorem tOf_spec (n : ℕ) : 2 * n + 2 ≤ 2 ^ 2 ^ tOf n := by
  unfold tOf
  exact (Nat.le_pow_clog (by norm_num) _).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_pow_clog (by norm_num) _))

variable (rk : ι → ℕ) (qf : ℕ → ℕ) (G : ℕ → ℕ → ι → Form ι)

/-- Replace all wires of rank `ρ`. -/
def stepF [DecidableEq ℕ] (ρ : ℕ) (F : Form ι) : Form ι :=
  substF (fun i => if rk i = ρ then G ρ (tOf (Form.norm F)) i else Form.var i) F

/-- Replace the wires of ranks `R, R - 1, …, 1`, in this order. -/
def elimF : ℕ → Form ι → Form ι
  | 0, F => F
  | R + 1, F => elimF R (stepF rk G (R + 1) F)

/-- Undo the residues: from the value of the final form to the value of the first one. -/
def elimσ : ℕ → Form ι → ℤ → ℤ
  | 0, _, z => z
  | R + 1, F, z =>
    cres ((qf (R + 1) : ℤ) ^ 2 ^ tOf (Form.norm F)) (elimσ R (stepF rk G (R + 1) F) z)

/-- All wires of the form have rank at most `R`. -/
def Form.rankLe (F : Form ι) (R : ℕ) : Prop := ∀ p ∈ F, ∀ k ∈ p.2, rk k ≤ R

theorem stepF_rank (R : ℕ) (F : Form ι) (hF : Form.rankLe rk F (R + 1))
    (hG : ∀ ρ t i, rk i = ρ → ∀ p ∈ G ρ t i, ∀ k ∈ p.2, rk k < ρ) :
    Form.rankLe rk (stepF rk G (R + 1) F) R := by
  intro q hq k hk
  obtain ⟨p, hp, i, hi, r, hr, hkr⟩ := mem_subst_wire _ F q hq k hk
  by_cases h : rk i = R + 1
  · rw [ifp _ _ h] at hr
    exact Nat.lt_succ_iff.mp (hG (R + 1) _ i h r hr k hkr)
  · rw [ifn _ _ h] at hr
    simp [Form.var] at hr
    rw [hr] at hkr
    have : k = i := by simpa using hkr
    rw [this]
    have := hF p hp i hi
    omega

/-- The value of the first form is recovered from the value of the last one. -/
theorem elim_val (u : ι → Bool) (hq : ∀ ρ, 2 ≤ qf ρ)
    (hGv : ∀ ρ t i, rk i = ρ → 1 ≤ ρ →
      ((qf ρ : ℤ) ^ 2 ^ t) ∣ Form.val (G ρ t i) u - (if u i = true then 1 else 0))
    (hG : ∀ ρ t i, rk i = ρ → ∀ p ∈ G ρ t i, ∀ k ∈ p.2, rk k < ρ) :
    ∀ (R : ℕ) (F : Form ι), Form.rankLe rk F R →
      Form.val F u = elimσ rk qf G R F (Form.val (elimF rk G R F) u)
  | 0, F, _ => rfl
  | R + 1, F, hF => by
    have ih := elim_val u hq hGv hG R (stepF rk G (R + 1) F) (stepF_rank rk G R F hF hG)
    rw [elimσ, elimF, ← ih]
    symm
    apply cres_eq
    · apply val_subst
      intro p _ i _
      by_cases h : rk i = R + 1
      · rw [ifp _ _ h]
        exact hGv (R + 1) _ i h (Nat.succ_pos R)
      · rw [ifn _ _ h, val_var, sub_self]
        exact dvd_zero _
    · have h1 := abs_val_le F u
      have h2 := tOf_spec (Form.norm F)
      have h3 : (2 : ℤ) ^ 2 ^ tOf (Form.norm F) ≤ (qf (R + 1) : ℤ) ^ 2 ^ tOf (Form.norm F) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq (R + 1)) _
      have h4 : ((2 * Form.norm F + 2 : ℕ) : ℤ) ≤ (2 : ℤ) ^ 2 ^ tOf (Form.norm F) := by
        exact_mod_cast h2
      have h5 : |Form.val F u| ≤ (Form.norm F : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h1
      push_cast at h4
      linarith

theorem elim_rank (hG : ∀ ρ t i, rk i = ρ → ∀ p ∈ G ρ t i, ∀ k ∈ p.2, rk k < ρ) :
    ∀ (R : ℕ) (F : Form ι), Form.rankLe rk F R → Form.rankLe rk (elimF rk G R F) 0
  | 0, _, hF => hF
  | R + 1, F, hF => elim_rank hG R _ (stepF_rank rk G R F hF hG)

end elim

/-! ## The measures along the elimination -/

section elimBounds

variable {ι : Type} (rk : ι → ℕ) (G : ℕ → ℕ → ι → Form ι)

theorem tOf_mono {a b : ℕ} (h : a ≤ b) : tOf a ≤ tOf b := by
  unfold tOf
  exact Nat.clog_mono_right _ (Nat.clog_mono_right _ (by omega))

theorem degLe_var (i : ι) : (Form.var i).degLe 1 := by
  intro p hp
  simp [Form.var] at hp
  rw [hp]
  simp

/-- One step, on the triple (norm, monomial size, number of monomials). -/
def bstep (nb db lb : ℕ → ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.1 * nb (tOf s.1) ^ s.2.1, s.2.1 * db (tOf s.1), s.2.2 * lb (tOf s.1) ^ s.2.1)

-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_4
private theorem wm__gh_jkivilin_5392a172_4 : True := trivial

theorem step_bounds (nb db lb : ℕ → ℕ) (hnb : Monotone nb) (hdb : Monotone db)
    (hlb : Monotone lb) (hnb1 : ∀ t, 1 ≤ nb t) (hdb1 : ∀ t, 1 ≤ db t) (hlb1 : ∀ t, 1 ≤ lb t)
    (hG : ∀ ρ t i, Form.norm (G ρ t i) ≤ nb t ∧ (G ρ t i).degLe (db t) ∧ (G ρ t i).length ≤ lb t)
    (ρ : ℕ) (F : Form ι) (s : ℕ × ℕ × ℕ) (h1 : Form.norm F ≤ s.1) (h2 : F.degLe s.2.1)
    (h3 : F.length ≤ s.2.2) :
    Form.norm (stepF rk G ρ F) ≤ (bstep nb db lb s).1 ∧
      (stepF rk G ρ F).degLe (bstep nb db lb s).2.1 ∧
      (stepF rk G ρ F).length ≤ (bstep nb db lb s).2.2 := by
  have ht := tOf_mono h1
  unfold stepF bstep
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_subst _ F (nb (tOf s.1)) s.2.1 (hnb1 _) h2 (fun p _ i _ => ?_)).trans
      (Nat.mul_le_mul_right _ h1)
    by_cases h : rk i = ρ
    · rw [ifp _ _ h]
      exact (hG ρ _ i).1.trans (hnb ht)
    · rw [ifn _ _ h, norm_var]
      exact hnb1 _
  · refine degLe_subst _ F s.2.1 (db (tOf s.1)) h2 (fun p _ i _ => ?_)
    by_cases h : rk i = ρ
    · rw [ifp _ _ h]
      exact degLe_mono _ _ _ (hG ρ _ i).2.1 (hdb ht)
    · rw [ifn _ _ h]
      exact degLe_mono _ _ _ (degLe_var i) (hdb1 _)
  · refine (length_subst _ F (lb (tOf s.1)) s.2.1 (hlb1 _) h2 (fun p _ i _ => ?_)).trans
      (Nat.mul_le_mul_right _ h3)
    by_cases h : rk i = ρ
    · rw [ifp _ _ h]
      exact (hG ρ _ i).2.2.trans (hlb ht)
    · rw [ifn _ _ h]
      exact (by simp [Form.var] : (Form.var i).length ≤ 1).trans (hlb1 _)

/-- The measures of the form after the ranks `R, …, 1` are removed. -/
theorem elim_bounds (nb db lb : ℕ → ℕ) (hnb : Monotone nb) (hdb : Monotone db)
    (hlb : Monotone lb) (hnb1 : ∀ t, 1 ≤ nb t) (hdb1 : ∀ t, 1 ≤ db t) (hlb1 : ∀ t, 1 ≤ lb t)
    (hG : ∀ ρ t i, Form.norm (G ρ t i) ≤ nb t ∧ (G ρ t i).degLe (db t) ∧ (G ρ t i).length ≤ lb t) :
    ∀ (R : ℕ) (F : Form ι) (s : ℕ × ℕ × ℕ), Form.norm F ≤ s.1 → F.degLe s.2.1 →
      F.length ≤ s.2.2 →
      Form.norm (elimF rk G R F) ≤ ((bstep nb db lb)^[R] s).1 ∧
        (elimF rk G R F).degLe ((bstep nb db lb)^[R] s).2.1 ∧
        (elimF rk G R F).length ≤ ((bstep nb db lb)^[R] s).2.2
  | 0, _, _, h1, h2, h3 => ⟨h1, h2, h3⟩
  | R + 1, F, s, h1, h2, h3 => by
    obtain ⟨a, b, c⟩ := step_bounds rk G nb db lb hnb hdb hlb hnb1 hdb1 hlb1 hG (R + 1) F s
      h1 h2 h3
    rw [elimF, Function.iterate_succ_apply]
    exact elim_bounds nb db lb hnb hdb hlb hnb1 hdb1 hlb1 hG R _ _ a b c

end elimBounds

/-! ## Prime powers: binomial forms and Lucas -/

section lucas

variable {ι : Type}

/-- The number of true sublists of length `k`: a binomial coefficient of the number of true
wires. -/
theorem count_sublists (u : ι → Bool) : ∀ (I : List ι) (k : ℕ),
    ((List.sublistsLen k I).filter (fun l => monTrue u l)).length
      = Nat.choose (I.filter (fun i => u i)).length k
  | I, 0 => by
    rw [List.sublistsLen_zero, Nat.choose_zero_right]
    rfl
  | [], k + 1 => by simp
  | a :: I, k + 1 => by
    rw [List.sublistsLen_succ_cons, List.filter_append, List.length_append,
      count_sublists u I (k + 1), List.filter_cons]
    have hm : ((List.map (List.cons a) (List.sublistsLen k I)).filter
        (fun l => monTrue u l)).length
        = if u a = true then ((List.sublistsLen k I).filter (fun l => monTrue u l)).length
          else 0 := by
      rw [List.filter_map, List.length_map]
      cases h : u a
      · simp [monTrue, Function.comp_def, h]
      · simp [monTrue, Function.comp_def, h]
    rw [hm, count_sublists u I k]
    cases h : u a
    · simp
    · simp [Nat.choose_succ_succ, Nat.add_comm]

/-- The binomial coefficient `C(c, k)` of the number `c` of true wires, as a form. -/
def binomForm (k : ℕ) (I : List ι) : Form ι := (List.sublistsLen k I).map (fun l => ((1 : ℤ), l))

theorem val_ones (L : List (List ι)) (u : ι → Bool) :
    Form.val (L.map (fun l => ((1 : ℤ), l))) u = ((L.filter (fun l => monTrue u l)).length : ℤ) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [List.map_cons, val_cons, ih, List.filter_cons]
    cases h : monTrue u l <;> simp
    ring

theorem val_binomForm (k : ℕ) (I : List ι) (u : ι → Bool) :
    Form.val (binomForm k I) u = (Nat.choose (I.filter (fun i => u i)).length k : ℤ) := by
  unfold binomForm
  rw [val_ones, count_sublists]

theorem choose_pow_mod (q : ℕ) [Fact q.Prime] : ∀ (i n : ℕ),
    Nat.choose n (q ^ i) ≡ n / q ^ i [MOD q]
  | 0, n => by simp [Nat.ModEq]
  | i + 1, n => by
    have hq : 0 < q := (Fact.out : q.Prime).pos
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := q ^ (i + 1)) (p := q)
    have e1 : q ^ (i + 1) % q = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
    have e2 : q ^ (i + 1) / q = q ^ i := by rw [pow_succ]; exact Nat.mul_div_cancel _ hq
    rw [e1, e2, Nat.choose_zero_right, Nat.one_mul] at h
    have h2 := choose_pow_mod q i (n / q)
    have e3 : n / q / q ^ i = n / q ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [e3] at h2
    exact h.trans h2

theorem pow_dvd_iff_digits (q : ℕ) (hq : 0 < q) : ∀ (e n : ℕ),
    q ^ e ∣ n ↔ ∀ i < e, q ∣ n / q ^ i
  | 0, n => by simp
  | e + 1, n => by
    rw [pow_succ]
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact (pow_dvd_iff_digits q hq e n).mp (Dvd.dvd.trans (Dvd.intro _ rfl) h) i hlt
      · obtain ⟨m, rfl⟩ := h
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos hq)]
        exact Dvd.intro _ rfl
    · intro h
      have h1 := (pow_dvd_iff_digits q hq e n).mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      obtain ⟨m, rfl⟩ := h1
      have h2 := h e (Nat.lt_succ_self e)
      rw [Nat.mul_div_cancel_left _ (Nat.pow_pos hq)] at h2
      exact Nat.mul_dvd_mul_left _ h2

/-- `q^e` divides `n` exactly when `q` divides the binomials `C(n, q^i)`, `i < e`. -/
theorem pow_dvd_iff_choose (q : ℕ) (hq : q.Prime) (e n : ℕ) :
    q ^ e ∣ n ↔ ∀ i < e, q ∣ Nat.choose n (q ^ i) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [pow_dvd_iff_digits q hq.pos]
  refine forall_congr' (fun i => forall_congr' (fun _ => ?_))
  exact ((choose_pow_mod q i n).dvd_iff (dvd_refl q)).symm

end lucas

/-! ## The form of "a prime power divides the number of true inputs" -/

section ppform

variable {ι : Type}

/-- One factor: `q` divides `C(c, q^i)`, amplified. -/
def ppFactor (q t : ℕ) (I : List ι) (i : ℕ) : Form ι :=
  QtF t (Form.sub1 (Form.pow (binomForm (q ^ i) I) (q - 1)))

/-- `q^e` divides the number of true wires of `I`: value 0 or 1 modulo `q^(2^t)`. -/
def ppForm (q e t : ℕ) (I : List ι) : Form ι := prodF ((List.range e).map (ppFactor q t I))

theorem val_ppFactor (q : ℕ) (hq : q.Prime) (t : ℕ) (I : List ι) (i : ℕ) (u : ι → Bool) :
    ((q : ℤ) ^ 2 ^ t) ∣ Form.val (ppFactor q t I i) u
      - (if q ∣ Nat.choose (I.filter (fun k => u k)).length (q ^ i) then 1 else 0) := by
  unfold ppFactor
  rw [val_QtF, val_sub1, val_pow, val_binomForm]
  have h := mod_ind q hq (Nat.choose (I.filter (fun k => u k)).length (q ^ i) : ℤ) t
  by_cases hd : q ∣ Nat.choose (I.filter (fun k => u k)).length (q ^ i)
  · rw [ifp _ _ hd]
    exact h.1 (Int.natCast_dvd_natCast.mpr hd)
  · rw [ifn _ _ hd, sub_zero]
    exact h.2 (fun hc => hd (Int.natCast_dvd_natCast.mp hc))

theorem val_ppForm (q : ℕ) (hq : q.Prime) (e t : ℕ) (I : List ι) (u : ι → Bool) :
    ((q : ℤ) ^ 2 ^ t) ∣ Form.val (ppForm q e t I) u
      - (if q ^ e ∣ (I.filter (fun k => u k)).length then 1 else 0) := by
  have h := prod_congr_mod ((q : ℤ) ^ 2 ^ t) (ppFactor q t I)
    (fun i => decide (q ∣ Nat.choose (I.filter (fun k => u k)).length (q ^ i))) u (List.range e)
    (fun i _ => by
      have := val_ppFactor q hq t I i u
      by_cases hd : q ∣ Nat.choose (I.filter (fun k => u k)).length (q ^ i)
      · rw [ifp _ _ hd] at this
        rw [ifp _ _ (decide_eq_true hd)]
        exact this
      · rw [ifn _ _ hd] at this
        rw [ifn _ _ (by rw [decide_eq_false hd]; simp)]
        exact this)
  have e1 : (monTrue (fun i => decide (q ∣ Nat.choose (I.filter (fun k => u k)).length (q ^ i)))
      (List.range e) = true) ↔ q ^ e ∣ (I.filter (fun k => u k)).length := by
    rw [pow_dvd_iff_choose q hq]
    unfold monTrue
    rw [List.all_eq_true]
    constructor
    · intro h' i hi
      exact of_decide_eq_true (h' i (List.mem_range.mpr hi))
    · intro h' i hi
      exact decide_eq_true (h' i (List.mem_range.mp hi))
  unfold ppForm
  by_cases hd : q ^ e ∣ (I.filter (fun k => u k)).length
  · rw [ifp _ _ hd]
    rw [ifp _ _ (e1.mpr hd)] at h
    exact h
  · rw [ifn _ _ hd]
    rw [ifn _ _ (fun hc => hd (e1.mp hc))] at h
    exact h

theorem norm_ones (L : List (List ι)) : Form.norm (L.map (fun l => ((1 : ℤ), l))) = L.length := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [List.map_cons, norm_cons, ih, List.length_cons]
    simp
    ring

theorem choose_le_succ_pow (K k m : ℕ) (hk : k ≤ m) : Nat.choose K k ≤ (K + 1) ^ m :=
  (Nat.choose_le_pow K k).trans ((Nat.pow_le_pow_left (Nat.le_succ K) k).trans
    (Nat.pow_le_pow_right (Nat.succ_pos K) hk))

/-- The measures of one factor, for any `m` with `q^i ≤ m` and `q ≤ m`. -/
theorem ppFactor_bounds (q t : ℕ) (I : List ι) (i m : ℕ) (hqi : q ^ i ≤ m) (hq : q ≤ m) :
    Form.norm (ppFactor q t I i) ≤ (5 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t ∧
      (ppFactor q t I i).degLe (3 ^ t * (m * m)) ∧
      (ppFactor q t I i).length ≤ (2 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t := by
  have hB1 : Form.norm (binomForm (q ^ i) I) ≤ (I.length + 1) ^ m := by
    unfold binomForm
    rw [norm_ones, List.length_sublistsLen]
    exact choose_le_succ_pow _ _ _ hqi
  have hB2 : (binomForm (q ^ i) I).length ≤ (I.length + 1) ^ m := by
    unfold binomForm
    rw [List.length_map, List.length_sublistsLen]
    exact choose_le_succ_pow _ _ _ hqi
  have hB3 : (binomForm (q ^ i) I).degLe m := by
    intro p hp
    unfold binomForm at hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    rw [(List.mem_sublistsLen.mp hl).2]
    exact hqi
  have hpw : ∀ a : ℕ, a ≤ (I.length + 1) ^ m → a ^ (q - 1) ≤ (I.length + 1) ^ (m * m) := by
    intro a ha
    calc a ^ (q - 1) ≤ ((I.length + 1) ^ m) ^ (q - 1) := Nat.pow_le_pow_left ha _
      _ ≤ ((I.length + 1) ^ m) ^ m :=
        Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos _)) (by omega)
      _ = (I.length + 1) ^ (m * m) := by rw [← pow_mul]
  unfold ppFactor
  refine ⟨?_, ?_, ?_⟩
  · have h1 := norm_QtF t (Form.sub1 (Form.pow (binomForm (q ^ i) I) (q - 1)))
    have h2 : Form.norm (Form.sub1 (Form.pow (binomForm (q ^ i) I) (q - 1)))
        ≤ 1 + (I.length + 1) ^ (m * m) := by
      rw [norm_sub1]
      exact Nat.add_le_add_left ((norm_pow _ _).trans (hpw _ hB1)) 1
    have h3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 h2) (3 ^ t)
    omega
  · have h1 := degLe_pow (binomForm (q ^ i) I) (q - 1) m hB3
    refine degLe_mono _ _ _ (degLe_QtF t _ _ (degLe_sub1 _ _ h1)) ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  · have h1 := length_QtF t (Form.sub1 (Form.pow (binomForm (q ^ i) I) (q - 1)))
    have h2 : (Form.sub1 (Form.pow (binomForm (q ^ i) I) (q - 1))).length
-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_5
        ≤ 1 + (I.length + 1) ^ (m * m) := by
      rw [length_sub1]
      exact Nat.add_le_add_left ((length_pow _ _).trans (hpw _ hB2)) 1
    have h3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h2) (3 ^ t)
    omega

/-- The measures of the prime-power form, for any `m ≥ q^e` (so `q ≤ m` and `e ≤ m`). -/
theorem ppForm_bounds (q e t : ℕ) (I : List ι) (m : ℕ) (hq2 : 2 ≤ q) (hm : q ^ e ≤ m)
    (he : 1 ≤ e) :
    Form.norm (ppForm q e t I) ≤ ((5 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t) ^ m ∧
      (ppForm q e t I).degLe (m * (3 ^ t * (m * m))) ∧
      (ppForm q e t I).length ≤ ((2 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t) ^ m := by
  have hqm : q ≤ m := (Nat.le_self_pow (by omega) q).trans hm
  have hem : e ≤ m := (Nat.lt_pow_self hq2).le.trans hm
  have hfac : ∀ F ∈ (List.range e).map (ppFactor q t I),
      Form.norm F ≤ (5 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t ∧
      F.degLe (3 ^ t * (m * m)) ∧
      F.length ≤ (2 * (1 + (I.length + 1) ^ (m * m))) ^ 3 ^ t := by
    intro F hF
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hF
    have hi' := List.mem_range.mp hi
    exact ppFactor_bounds q t I i m
      ((Nat.pow_le_pow_right (by omega) hi'.le).trans hm) hqm
  have hlen : ((List.range e).map (ppFactor q t I)).length = e := by simp
  unfold ppForm
  refine ⟨?_, ?_, ?_⟩
  · have h := norm_prodF _ _ (fun F hF => (hfac F hF).1)
    rw [hlen] at h
    exact h.trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hem)
  · have h := degLe_prodF _ _ (fun F hF => (hfac F hF).2.1)
    rw [hlen] at h
    exact degLe_mono _ _ _ h (Nat.mul_le_mul_right _ hem)
  · have h := length_prodF _ _ (fun F hF => (hfac F hF).2.2)
    rw [hlen] at h
    exact h.trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hem)

end ppform

/-! ## The forms of the random OR and AND -/

section randforms

variable {ι : Type}

/-- The random OR: some set has an odd number of true wires. -/
def orApprox (u : ι → Bool) (Ss : List (List ι)) : Bool :=
  Ss.any (fun S => decide (¬ 2 ∣ (S.filter (fun i => u i)).length))

/-- The random AND: every set has an even number of false wires. -/
def andApprox (u : ι → Bool) (Ss : List (List ι)) : Bool :=
  Ss.all (fun S => decide (2 ∣ (S.filter (fun i => !u i)).length))

private theorem wm__gh_jkivilin_5392a172_5 : True := trivial

def orForm (t : ℕ) (Ss : List (List ι)) : Form ι := Form.sub1 (prodF (Ss.map (modForm 2 t)))

/-- One factor of the random AND: the number of false wires of `S` is even. -/
def andFactor (t : ℕ) (S : List ι) : Form ι :=
  if S.length % 2 = 0 then modForm 2 t S else Form.sub1 (modForm 2 t S)

def andForm (t : ℕ) (Ss : List (List ι)) : Form ι := prodF (Ss.map (andFactor t))

theorem orApprox_eq (u : ι → Bool) (Ss : List (List ι)) :
    orApprox u Ss = !monTrue (fun S => decide (2 ∣ (S.filter (fun i => u i)).length)) Ss := by
  unfold orApprox monTrue
  induction Ss with
  | nil => rfl
  | cons S Ss ih =>
    rw [List.any_cons, List.all_cons, ih]
    by_cases hd : 2 ∣ (S.filter (fun i => u i)).length <;> simp [hd]

theorem val_orForm (t : ℕ) (Ss : List (List ι)) (u : ι → Bool) :
    ((2 : ℤ) ^ 2 ^ t) ∣ Form.val (orForm t Ss) u - (if orApprox u Ss = true then 1 else 0) := by
  have h := prod_congr_mod ((2 : ℤ) ^ 2 ^ t) (modForm 2 t)
    (fun S => decide (2 ∣ (S.filter (fun i => u i)).length)) u Ss
    (fun S _ => by
      have := val_modForm 2 Nat.prime_two t S u
      by_cases hd : 2 ∣ (S.filter (fun i => u i)).length
      · rw [ifp _ _ hd] at this
        rw [ifp _ _ (decide_eq_true hd)]
        exact_mod_cast this
      · rw [ifn _ _ hd] at this
        rw [ifn _ _ (by rw [decide_eq_false hd]; simp)]
        exact_mod_cast this)
  have e := orApprox_eq u Ss
  unfold orForm
  rw [val_sub1, e]
  cases hm : monTrue (fun S => decide (2 ∣ (S.filter (fun i => u i)).length)) Ss
  · rw [hm] at h
    simp only [Bool.false_eq_true, ite_false, sub_zero, Bool.not_false, ite_true] at h ⊢
    have e2 : 1 - Form.val (prodF (Ss.map (modForm 2 t))) u - 1
        = -(Form.val (prodF (Ss.map (modForm 2 t))) u) := by ring
    rw [e2]
    exact (dvd_neg).mpr h
  · rw [hm] at h
    simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, sub_zero] at h ⊢
    have e2 : 1 - Form.val (prodF (Ss.map (modForm 2 t))) u
        = -(Form.val (prodF (Ss.map (modForm 2 t))) u - 1) := by ring
    rw [e2]
    exact (dvd_neg).mpr h

theorem filter_not_len (S : List ι) (u : ι → Bool) :
    (S.filter (fun i => !u i)).length + (S.filter (fun i => u i)).length = S.length := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    cases h : u a <;> simp <;> omega

theorem val_andFactor (t : ℕ) (S : List ι) (u : ι → Bool) :
    ((2 : ℤ) ^ 2 ^ t) ∣ Form.val (andFactor t S) u
      - (if 2 ∣ (S.filter (fun i => !u i)).length then 1 else 0) := by
  have h := val_modForm 2 Nat.prime_two t S u
  have hl := filter_not_len S u
  unfold andFactor
  by_cases hS : S.length % 2 = 0
  · rw [ifp _ _ hS]
    by_cases hd : 2 ∣ (S.filter (fun i => u i)).length
    · rw [ifp _ _ hd] at h
      rw [ifp _ _ (by omega)]
      exact_mod_cast h
    · rw [ifn _ _ hd] at h
      rw [ifn _ _ (by omega)]
      exact_mod_cast h
  · rw [ifn _ _ hS, val_sub1]
    by_cases hd : 2 ∣ (S.filter (fun i => u i)).length
    · rw [ifp _ _ hd] at h
      rw [ifn _ _ (by omega), sub_zero]
      have e2 : 1 - Form.val (modForm 2 t S) u = -(Form.val (modForm 2 t S) u - 1) := by ring
      rw [e2]
      exact (dvd_neg).mpr (by exact_mod_cast h)
    · rw [ifn _ _ hd, sub_zero] at h
      rw [ifp _ _ (by omega)]
      have e2 : 1 - Form.val (modForm 2 t S) u - 1 = -(Form.val (modForm 2 t S) u) := by ring
      rw [e2]
      exact (dvd_neg).mpr (by exact_mod_cast h)

theorem val_andForm (t : ℕ) (Ss : List (List ι)) (u : ι → Bool) :
    ((2 : ℤ) ^ 2 ^ t) ∣ Form.val (andForm t Ss) u - (if andApprox u Ss = true then 1 else 0) := by
  have h := prod_congr_mod ((2 : ℤ) ^ 2 ^ t) (andFactor t)
    (fun S => decide (2 ∣ (S.filter (fun i => !u i)).length)) u Ss
    (fun S _ => by
      have := val_andFactor t S u
      by_cases hd : 2 ∣ (S.filter (fun i => !u i)).length
      · rw [ifp _ _ hd] at this
        rw [ifp _ _ (decide_eq_true hd)]
        exact this
      · rw [ifn _ _ hd] at this
        rw [ifn _ _ (by rw [decide_eq_false hd]; simp)]
        exact this)
  exact h

end randforms

/-! ## The measures of the random forms -/

section randbounds

variable {ι : Type}

theorem mod2_bounds (t : ℕ) (S : List ι) (K : ℕ) (hK : S.length ≤ K) :
    Form.norm (modForm 2 t S) ≤ (5 * (1 + K)) ^ 3 ^ t ∧ (modForm 2 t S).degLe (3 ^ t) ∧
      (modForm 2 t S).length ≤ (2 * (1 + K)) ^ 3 ^ t := by
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_modForm 2 t S).trans (Nat.pow_le_pow_left ?_ _)
    simp only [Nat.add_one_sub_one, pow_one]
    omega
  · have := degLe_modForm 2 t S
    simpa using this
  · refine (length_modForm 2 t S).trans (Nat.pow_le_pow_left ?_ _)
    simp only [Nat.add_one_sub_one, pow_one]
    omega

theorem andFactor_bounds (t : ℕ) (S : List ι) (K : ℕ) (hK : S.length ≤ K) :
    Form.norm (andFactor t S) ≤ 1 + (5 * (1 + K)) ^ 3 ^ t ∧ (andFactor t S).degLe (3 ^ t) ∧
      (andFactor t S).length ≤ 1 + (2 * (1 + K)) ^ 3 ^ t := by
  obtain ⟨h1, h2, h3⟩ := mod2_bounds t S K hK
  unfold andFactor
  split
  · exact ⟨h1.trans (Nat.le_add_left _ _), h2, h3.trans (Nat.le_add_left _ _)⟩
  · refine ⟨?_, degLe_sub1 _ _ h2, ?_⟩
    · rw [norm_sub1]; omega
    · rw [length_sub1]; omega

/-- The measures of the random OR and AND over `ρ` sets of at most `K` wires. -/
theorem rand_bounds (t : ℕ) (Ss : List (List ι)) (K ρ : ℕ) (hK : ∀ S ∈ Ss, S.length ≤ K)
    (hρ : Ss.length ≤ ρ) :
    (Form.norm (orForm t Ss) ≤ 1 + (1 + (5 * (1 + K)) ^ 3 ^ t) ^ ρ ∧
      (orForm t Ss).degLe (ρ * 3 ^ t) ∧
      (orForm t Ss).length ≤ 1 + (1 + (2 * (1 + K)) ^ 3 ^ t) ^ ρ) ∧
    (Form.norm (andForm t Ss) ≤ 1 + (1 + (5 * (1 + K)) ^ 3 ^ t) ^ ρ ∧
      (andForm t Ss).degLe (ρ * 3 ^ t) ∧
      (andForm t Ss).length ≤ 1 + (1 + (2 * (1 + K)) ^ 3 ^ t) ^ ρ) := by
  have hpos1 : 0 < 1 + (5 * (1 + K)) ^ 3 ^ t := Nat.add_pos_left Nat.one_pos _
  have hpos2 : 0 < 1 + (2 * (1 + K)) ^ 3 ^ t := Nat.add_pos_left Nat.one_pos _
  constructor
  · have hf : ∀ F ∈ Ss.map (modForm 2 t), Form.norm F ≤ 1 + (5 * (1 + K)) ^ 3 ^ t ∧
        F.degLe (3 ^ t) ∧ F.length ≤ 1 + (2 * (1 + K)) ^ 3 ^ t := by
      intro F hF
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hF
      obtain ⟨h1, h2, h3⟩ := mod2_bounds t S K (hK S hS)
      exact ⟨h1.trans (Nat.le_add_left _ _), h2, h3.trans (Nat.le_add_left _ _)⟩
    have a := norm_prodF _ _ (fun F hF => (hf F hF).1)
    have b := degLe_prodF _ _ (fun F hF => (hf F hF).2.1)
    have c := length_prodF _ _ (fun F hF => (hf F hF).2.2)
    rw [List.length_map] at a b c
    unfold orForm
    refine ⟨?_, degLe_sub1 _ _ (degLe_mono _ _ _ b (Nat.mul_le_mul_right _ hρ)), ?_⟩
    · rw [norm_sub1]
      exact Nat.add_le_add_left (a.trans (Nat.pow_le_pow_right hpos1 hρ)) 1
    · rw [length_sub1]
      exact Nat.add_le_add_left (c.trans (Nat.pow_le_pow_right hpos2 hρ)) 1
  · have hf : ∀ F ∈ Ss.map (andFactor t), Form.norm F ≤ 1 + (5 * (1 + K)) ^ 3 ^ t ∧
        F.degLe (3 ^ t) ∧ F.length ≤ 1 + (2 * (1 + K)) ^ 3 ^ t := by
      intro F hF
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hF
      exact andFactor_bounds t S K (hK S hS)
    have a := norm_prodF _ _ (fun F hF => (hf F hF).1)
    have b := degLe_prodF _ _ (fun F hF => (hf F hF).2.1)
    have c := length_prodF _ _ (fun F hF => (hf F hF).2.2)
    rw [List.length_map] at a b c
    unfold andForm
    exact ⟨(a.trans (Nat.pow_le_pow_right hpos1 hρ)).trans (Nat.le_add_left _ _),
      degLe_mono _ _ _ b (Nat.mul_le_mul_right _ hρ),
      (c.trans (Nat.pow_le_pow_right hpos2 hρ)).trans (Nat.le_add_left _ _)⟩

end randbounds

/-! ## Seeds, hash sets, and the count of bad seeds -/

section seeds

/-- A seed: for every level `j ≤ w + 1` and every trial, a 0/1 matrix with `j` rows. -/
abbrev Seed (w r : ℕ) := (j : Fin (w + 2)) → Fin r → (Fin j.val → Fin w → ZMod 2)

/-- The hash key of wire `i`: the low `w` bits of `i + 1`. -/
def bin (w i : ℕ) : Fin w → ZMod 2 := fun b => if (i + 1).testBit b.val = true then 1 else 0

theorem bin_bits (w i k : ℕ) (hi : i + 1 < 2 ^ w) (hk : k + 1 < 2 ^ w) (h : bin w i = bin w k) :
    i = k := by
  have key : ∀ b, (i + 1).testBit b = (k + 1).testBit b := by
    intro b
    by_cases hb : b < w
    · have := congrFun h ⟨b, hb⟩
      unfold bin at this
      cases h1 : (i + 1).testBit b <;> cases h2 : (k + 1).testBit b <;> simp [h1, h2] at this ⊢
    · have hw : 2 ^ w ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have := Nat.eq_of_testBit_eq key
  omega

theorem bin_ne_zero (w i : ℕ) (hi : i + 1 < 2 ^ w) : bin w i ≠ 0 := by
-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_6
  intro h
  have key : ∀ b, (i + 1).testBit b = (0 : ℕ).testBit b := by
    intro b
    rw [Nat.zero_testBit]
    by_cases hb : b < w
    · have := congrFun h ⟨b, hb⟩
      unfold bin at this
      cases h1 : (i + 1).testBit b
      · rfl
      · simp [h1] at this
    · have hw : 2 ^ w ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.testBit_lt_two_pow (by omega)
  have := Nat.eq_of_testBit_eq key
  omega

/-- The wires of `D` that survive the matrix of level `j`, trial `l`. -/
def hashSet {w r : ℕ} (σ : Seed w r) (j : Fin (w + 2)) (l : Fin r) (D : List ℕ) : List ℕ :=
  D.filter (fun i => decide (σ j l ∈ surv j.val (bin w i)))

/-- Among the marked wires of `D` (at least one), all hash sets have an even number: this
happens for at most a `(7/8)^r` share of the seeds. -/
theorem bad_seed_bound (w r : ℕ) (D : List ℕ) (mk : ℕ → Bool) (hD : D.Nodup)
    (hw : ∀ i ∈ D, i + 1 < 2 ^ w) (hT : ∃ i ∈ D, mk i = true) :
    8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
      ∀ j l, 2 ∣ ((hashSet σ j l D).filter (fun i => mk i)).length)).card
      ≤ 7 ^ r * Fintype.card (Seed w r) := by
  classical
  -- the marked wires
  obtain ⟨T, hTdef⟩ : ∃ T, T = D.filter (fun i => mk i) := ⟨_, rfl⟩
  have hTnd : T.Nodup := by rw [hTdef]; exact hD.filter _
  have hTw : ∀ i ∈ T, i + 1 < 2 ^ w := by
    intro i hi
    rw [hTdef] at hi
    exact hw i (List.mem_filter.mp hi).1
  have hTpos : 0 < T.length := by
    obtain ⟨i, hi, hm⟩ := hT
    exact List.length_pos_of_mem (hTdef ▸ List.mem_filter.mpr ⟨hi, hm⟩)
  have hTle : T.length < 2 ^ w := by
    have hsub : T.toFinset ⊆ Finset.range (2 ^ w - 1) := by
      intro i hi
      have := hTw i (List.mem_toFinset.mp hi)
      exact Finset.mem_range.mpr (by omega)
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hTnd, Finset.card_range] at this
    have : 0 < 2 ^ w := Nat.pow_pos (by norm_num)
    omega
  -- its keys
  have hinj : ∀ a ∈ T, ∀ b ∈ T, bin w a = bin w b → a = b :=
    fun a ha b hb h => bin_bits w a b (hTw a ha) (hTw b hb) h
  let TF : Finset (Fin w → ZMod 2) := (T.map (bin w)).toFinset
  have hTFnd : (T.map (bin w)).Nodup := List.Nodup.map_on hinj hTnd
  have hTFcard : TF.card = T.length := by
    show (T.map (bin w)).toFinset.card = _
    rw [List.toFinset_card_of_nodup hTFnd, List.length_map]
  have hTF0 : ∀ t ∈ TF, t ≠ 0 := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact bin_ne_zero w i (hTw i hi)
  -- the level
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = Nat.clog 2 (2 * T.length) := ⟨_, rfl⟩
  have h2 : 2 * TF.card ≤ 2 ^ j0 := by
    rw [hTFcard, hj0]
    exact Nat.le_pow_clog (by norm_num) _
  have h1 : 2 ^ j0 ≤ 4 * TF.card := by
    rw [hTFcard]
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (x := 2 * T.length) (by omega)
    rw [← hj0] at hlt
    have hj1 : 1 ≤ j0 := by
      rw [hj0]
      exact Nat.clog_pos (by norm_num) (by omega)
    have e : 2 ^ j0 = 2 * 2 ^ (j0 - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [Nat.pred_eq_sub_one] at hlt
    omega
  have hj0w : j0 < w + 2 := by
    have : j0 ≤ w + 1 := by
      rw [hj0]
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      omega
    omega
  have hiso := isolate TF hTF0 j0 h1 h2
  -- the allowed matrices at each level
  let good : (j : Fin (w + 2)) → (Fin j.val → Fin w → ZMod 2) → Prop :=
    fun j A => (TF.filter (fun t => A ∈ surv j.val t)).card = 1
  let Bj : (j : Fin (w + 2)) → Finset (Fin j.val → Fin w → ZMod 2) :=
    fun j => Finset.univ.filter (fun A => j = ⟨j0, hj0w⟩ → ¬ good j A)
  have hsub : (Finset.univ.filter (fun σ : Seed w r =>
      ∀ j l, 2 ∣ ((hashSet σ j l D).filter (fun i => mk i)).length))
      ⊆ Fintype.piFinset (fun j => Fintype.piFinset (fun _ : Fin r => Bj j)) := by
    intro σ hσ
    have hev := (Finset.mem_filter.mp hσ).2
    rw [Fintype.mem_piFinset]
    intro j
    rw [Fintype.mem_piFinset]
    intro l
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hj hg => ?_⟩
    have hlen : ((hashSet σ j l D).filter (fun i => mk i)).length
        = (TF.filter (fun t => σ j l ∈ surv j.val t)).card := by
      have e1 : (hashSet σ j l D).filter (fun i => mk i)
          = T.filter (fun i => decide (σ j l ∈ surv j.val (bin w i))) := by
        unfold hashSet
        rw [hTdef, List.filter_filter, List.filter_filter]
        congr 1
        funext i
        exact Bool.and_comm _ _
      rw [e1]
      have e2 : (T.filter (fun i => decide (σ j l ∈ surv j.val (bin w i)))).length
          = ((T.map (bin w)).filter (fun t => decide (σ j l ∈ surv j.val t))).length := by
        rw [List.filter_map, List.length_map]
        rfl
      rw [e2, ← List.toFinset_card_of_nodup (hTFnd.filter _), List.toFinset_filter]
      congr 1
    have := hev j l
    rw [hlen, hg] at this
    omega
  have hcard := Finset.card_le_card hsub
  rw [Fintype.card_piFinset] at hcard
  have hcard' : (Finset.univ.filter (fun σ : Seed w r =>
      ∀ j l, 2 ∣ ((hashSet σ j l D).filter (fun i => mk i)).length)).card
      ≤ ∏ j : Fin (w + 2), (Bj j).card ^ r := by
    refine hcard.trans (le_of_eq ?_)
    apply Finset.prod_congr rfl
    intro j _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hseed : Fintype.card (Seed w r)
      = ∏ j : Fin (w + 2), (Fintype.card (Fin j.val → Fin w → ZMod 2)) ^ r := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro j _
    rw [Fintype.card_fun, Fintype.card_fin]
  -- the factors
  have hterm : ∀ j : Fin (w + 2),
      (if j = ⟨j0, hj0w⟩ then 8 else 1) * (Bj j).card
        ≤ (if j = ⟨j0, hj0w⟩ then 7 else 1) * Fintype.card (Fin j.val → Fin w → ZMod 2) := by
    intro j
    by_cases hj : j = ⟨j0, hj0w⟩
    · subst hj
      rw [ifp _ _ rfl, ifp _ _ rfl]
      have hsplit : (Finset.univ.filter (fun A : Fin j0 → Fin w → ZMod 2 =>
          (TF.filter (fun t => A ∈ surv j0 t)).card = 1)).card
          + (Bj ⟨j0, hj0w⟩).card = Fintype.card (Fin j0 → Fin w → ZMod 2) := by
        have := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin j0 → Fin w → ZMod 2)))
          (fun A => (TF.filter (fun t => A ∈ surv j0 t)).card = 1)
        rw [Finset.card_univ] at this
        rw [← this]
        congr 2
        ext A
        simp [Bj, good]
      have hP : Fintype.card (Fin j0 → Fin w → ZMod 2) = (2 ^ w) ^ j0 := by
        simp [ZMod.card]
      rw [hP] at hsplit ⊢
      omega
    · rw [ifn _ _ hj, ifn _ _ hj, Nat.one_mul, Nat.one_mul]
      exact Finset.card_le_univ _
  have hprod := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (w + 2))))
    (fun j _ => Nat.pow_le_pow_left (hterm j) r)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true] at hprod
  rw [hseed]
  simp only [Finset.prod_pow]
  exact (Nat.mul_le_mul_left _ (by simpa only [Finset.prod_pow] using hcard')).trans hprod

end seeds

/-! ## Which wires a form mentions -/

section wiresin

variable {ι : Type}

/-- Every wire of the form satisfies `S`. -/
def Form.wiresIn (F : Form ι) (S : ι → Prop) : Prop := ∀ p ∈ F, ∀ k ∈ p.2, S k

private theorem wm__gh_jkivilin_5392a172_6 : True := trivial

theorem wiresIn_nil (S : ι → Prop) : Form.wiresIn ([] : Form ι) S := by
  intro p hp
  simp at hp

theorem wiresIn_one (S : ι → Prop) : Form.wiresIn (Form.one : Form ι) S := by
  intro p hp k hk
  simp [Form.one] at hp
  rw [hp] at hk
  simp at hk

theorem wiresIn_var (S : ι → Prop) (i : ι) (h : S i) : Form.wiresIn (Form.var i) S := by
  intro p hp k hk
  simp [Form.var] at hp
  rw [hp] at hk
  have : k = i := by simpa using hk
  rw [this]
  exact h

theorem wiresIn_append (S : ι → Prop) (F G : Form ι) (hF : F.wiresIn S) (hG : G.wiresIn S) :
    (F ++ G).wiresIn S := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hF p h
  · exact hG p h

theorem wiresIn_smul (S : ι → Prop) (c : ℤ) (F : Form ι) (hF : F.wiresIn S) :
    (Form.smul c F).wiresIn S := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact hF r hr

theorem wiresIn_mul (S : ι → Prop) (F G : Form ι) (hF : F.wiresIn S) (hG : G.wiresIn S) :
    (Form.mul F G).wiresIn S := by
  intro q hq k hk
  rcases mem_mul_wire F G q hq k hk with ⟨p, hp, h⟩ | ⟨r, hr, h⟩
  · exact hF p hp k h
  · exact hG r hr k h

theorem wiresIn_prodF (S : ι → Prop) (l : List (Form ι)) (h : ∀ F ∈ l, F.wiresIn S) :
    (prodF l).wiresIn S := by
  intro q hq k hk
  obtain ⟨F, hF, p, hp, hkp⟩ := mem_prodF_wire l q hq k hk
  exact h F hF p hp k hkp

theorem wiresIn_pow (S : ι → Prop) (F : Form ι) (n : ℕ) (hF : F.wiresIn S) :
    (Form.pow F n).wiresIn S :=
  wiresIn_prodF S _ (fun G hG => by rw [List.eq_of_mem_replicate hG]; exact hF)

theorem wiresIn_sub1 (S : ι → Prop) (F : Form ι) (hF : F.wiresIn S) : (Form.sub1 F).wiresIn S :=
  wiresIn_append S _ _ (wiresIn_one S) (wiresIn_smul S _ _ hF)

theorem wiresIn_QF (S : ι → Prop) (F : Form ι) (hF : F.wiresIn S) : (QF F).wiresIn S :=
  wiresIn_append S _ _ (wiresIn_smul S _ _ (wiresIn_mul S _ _ hF hF))
    (wiresIn_smul S _ _ (wiresIn_mul S _ _ hF (wiresIn_mul S _ _ hF hF)))

theorem wiresIn_QtF (S : ι → Prop) (t : ℕ) (F : Form ι) (hF : F.wiresIn S) :
    (QtF t F).wiresIn S := by
  induction t with
  | zero => exact hF
  | succ t ih => exact wiresIn_QF S _ ih

theorem wiresIn_sumVars (S : ι → Prop) (I : List ι) (h : ∀ i ∈ I, S i) :
    (sumVars I).wiresIn S := by
  intro p hp k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have : k = i := by simpa using hk
  rw [this]
  exact h i hi

theorem wiresIn_modForm (S : ι → Prop) (q t : ℕ) (I : List ι) (h : ∀ i ∈ I, S i) :
    (modForm q t I).wiresIn S :=
  wiresIn_QtF S t _ (wiresIn_sub1 S _ (wiresIn_pow S _ _ (wiresIn_sumVars S I h)))

-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_7
private theorem wm__gh_jkivilin_5392a172_7 : True := trivial

theorem wiresIn_binomForm (S : ι → Prop) (k : ℕ) (I : List ι) (h : ∀ i ∈ I, S i) :
    (binomForm k I).wiresIn S := by
  intro p hp j hj
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
  exact h j ((List.mem_sublistsLen.mp hl).1.subset hj)

theorem wiresIn_ppForm (S : ι → Prop) (q e t : ℕ) (I : List ι) (h : ∀ i ∈ I, S i) :
    (ppForm q e t I).wiresIn S :=
  wiresIn_prodF S _ (fun F hF => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hF
    exact wiresIn_QtF S t _ (wiresIn_sub1 S _ (wiresIn_pow S _ _ (wiresIn_binomForm S _ I h))))

theorem wiresIn_orForm (S : ι → Prop) (t : ℕ) (Ss : List (List ι)) (h : ∀ T ∈ Ss, ∀ i ∈ T, S i) :
    (orForm t Ss).wiresIn S :=
  wiresIn_sub1 S _ (wiresIn_prodF S _ (fun F hF => by
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hF
    exact wiresIn_modForm S 2 t T (h T hT)))

theorem wiresIn_andForm (S : ι → Prop) (t : ℕ) (Ss : List (List ι))
    (h : ∀ T ∈ Ss, ∀ i ∈ T, S i) : (andForm t Ss).wiresIn S :=
  wiresIn_prodF S _ (fun F hF => by
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hF
    unfold andFactor
    split
    · exact wiresIn_modForm S 2 t T (h T hT)
    · exact wiresIn_sub1 S _ (wiresIn_modForm S 2 t T (h T hT)))

end wiresin

/-! ## From a signed form to monomials with multiplicity -/

section monomials

variable {ι : Type} {n : ℕ}

/-- The monomials of a form over the inputs: each monomial is repeated as often as its
coefficient modulo `M` says. -/
def monsOf (g : ι → Option (Fin n)) (M : ℤ) (E : Form ι) : List (Finset (Fin n)) :=
  E.flatMap (fun p => List.replicate (p.1 % M).toNat ((p.2.filterMap g).toFinset))

theorem monTrue_map (g : ι → Option (Fin n)) (u : ι → Bool) (x : Fin n → Bool) (l : List ι)
    (hg : ∀ k ∈ l, ∃ i, g k = some i ∧ u k = x i) :
    monTrue u l = decide (∀ i ∈ (l.filterMap g).toFinset, x i = true) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold monTrue
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    obtain ⟨k, hk, hki⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hi)
    obtain ⟨i', hi', hu⟩ := hg k hk
    rw [hki] at hi'
    cases hi'
    rw [← hu]
    exact h k hk
  · intro h k hk
    obtain ⟨i, hi, hu⟩ := hg k hk
    rw [hu]
    exact h i (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k, hk, hi⟩))

/-- The number of true monomials is the value of the form modulo `M`. -/
theorem monsOf_count (g : ι → Option (Fin n)) (M : ℤ) (hM : 0 < M) (u : ι → Bool)
    (x : Fin n → Bool) (E : Form ι) (hg : ∀ p ∈ E, ∀ k ∈ p.2, ∃ i, g k = some i ∧ u k = x i) :
    M ∣ (((monsOf g M E).filter (fun t => decide (∀ i ∈ t, x i = true))).length : ℤ)
      - Form.val E u := by
  induction E with
  | nil => simp [monsOf, Form.val]
  | cons p E ih =>
    have ih' := ih (fun q hq => hg q (List.mem_cons_of_mem _ hq))
    have e1 : monsOf g M (p :: E)
        = List.replicate (p.1 % M).toNat ((p.2.filterMap g).toFinset) ++ monsOf g M E := rfl
    rw [e1, List.filter_append, List.length_append, val_cons,
      monTrue_map g u x p.2 (hg p List.mem_cons_self)]
    have hnn : 0 ≤ p.1 % M := Int.emod_nonneg _ hM.ne'
    by_cases ht : ∀ i ∈ (p.2.filterMap g).toFinset, x i = true
    · have e2 : (List.replicate (p.1 % M).toNat ((p.2.filterMap g).toFinset)).filter
          (fun t => decide (∀ i ∈ t, x i = true))
          = List.replicate (p.1 % M).toNat ((p.2.filterMap g).toFinset) := by
        rw [List.filter_eq_self]
        intro t ht'
        rw [List.eq_of_mem_replicate ht']
        exact decide_eq_true ht
      rw [e2, List.length_replicate, ifp _ _ (decide_eq_true ht)]
      push_cast
      rw [Int.toNat_of_nonneg hnn]
      have e3 : p.1 % M + ((monsOf g M E).filter (fun t => decide (∀ i ∈ t, x i = true))).length
          - (p.1 + Form.val E u)
          = (p.1 % M - p.1) + ((((monsOf g M E).filter
              (fun t => decide (∀ i ∈ t, x i = true))).length : ℤ) - Form.val E u) := by ring
      rw [e3]
      refine dvd_add ?_ ih'
      have := Int.emod_add_mul_ediv p.1 M
      exact ⟨-(p.1 / M), by linarith⟩
    · have e2 : (List.replicate (p.1 % M).toNat ((p.2.filterMap g).toFinset)).filter
          (fun t => decide (∀ i ∈ t, x i = true)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht'
        rw [List.eq_of_mem_replicate ht']
        simpa using ht
      rw [e2, ifn _ _ (by rw [decide_eq_false ht]; simp)]
      simpa using ih'

theorem monsOf_length (g : ι → Option (Fin n)) (M : ℤ) (hM : 0 < M) (E : Form ι) :
    (monsOf g M E).length ≤ E.length * M.toNat := by
  induction E with
  | nil => simp [monsOf]
  | cons p E ih =>
    have e1 : monsOf g M (p :: E)
        = List.replicate (p.1 % M).toNat ((p.2.filterMap g).toFinset) ++ monsOf g M E := rfl
    rw [e1, List.length_append, List.length_replicate, List.length_cons, Nat.succ_mul]
    have h1 : (p.1 % M).toNat ≤ M.toNat :=
      Int.toNat_le_toNat (Int.emod_lt_of_pos _ hM).le
    omega

theorem monsOf_card (g : ι → Option (Fin n)) (M : ℤ) (E : Form ι) (D : ℕ) (hD : E.degLe D) :
    ∀ t ∈ monsOf g M E, t.card ≤ D := by
  intro t ht
  unfold monsOf at ht
  obtain ⟨p, hp, ht'⟩ := List.mem_flatMap.mp ht
  rw [List.eq_of_mem_replicate ht']
  exact (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (hD p hp))

end monomials

/-! # Lists built one element at a time (the wires and the depths of a circuit) -/

section snoc

variable {α β : Type}

theorem snoc_length (F : β → List α → α) : ∀ (gs : List β) (W : List α),
    (gs.foldl (fun W g => W ++ [F g W]) W).length = W.length + gs.length
  | [], W => rfl
  | g :: gs, W => by
    rw [List.foldl_cons, snoc_length F gs, List.length_append, List.length_singleton,
      List.length_cons]
    omega

theorem snoc_prefix (F : β → List α → α) (d : α) : ∀ (gs : List β) (W : List α) (i : ℕ),
    i < W.length → (gs.foldl (fun W g => W ++ [F g W]) W).getD i d = W.getD i d
  | [], _, _, _ => rfl
  | g :: gs, W, i, hi => by
    rw [List.foldl_cons, snoc_prefix F d gs _ i (by rw [List.length_append]; omega),
      List.getD_append _ _ _ _ hi]

/-- The lists after the first `k` steps. -/
def snocAt (F : β → List α → α) (gs : List β) (W : List α) (k : ℕ) : List α :=
  (gs.take k).foldl (fun W g => W ++ [F g W]) W

theorem snocAt_length (F : β → List α → α) (gs : List β) (W : List α) (k : ℕ)
    (hk : k ≤ gs.length) : (snocAt F gs W k).length = W.length + k := by
  unfold snocAt
  rw [snoc_length, List.length_take, min_eq_left hk]

theorem snoc_split (F : β → List α → α) (gs : List β) (W : List α) (k : ℕ) :
    gs.foldl (fun W g => W ++ [F g W]) W
      = (gs.drop k).foldl (fun W g => W ++ [F g W]) (snocAt F gs W k) := by
  unfold snocAt
  rw [← List.foldl_append, List.take_append_drop]

/-- Earlier entries of the final list are the entries of the list after `k` steps. -/
theorem snoc_early (F : β → List α → α) (d : α) (gs : List β) (W : List α) (k i : ℕ)
    (hk : k ≤ gs.length) (hi : i < W.length + k) :
    (gs.foldl (fun W g => W ++ [F g W]) W).getD i d = (snocAt F gs W k).getD i d := by
  rw [snoc_split F gs W k]
  exact snoc_prefix F d _ _ i (by rw [snocAt_length F gs W k hk]; exact hi)

/-- Entry `|W| + k` of the final list is step `k` applied to the list before it. -/
theorem snoc_get (F : β → List α → α) (d : α) : ∀ (gs : List β) (W : List α) (k : ℕ)
    (hk : k < gs.length),
    (gs.foldl (fun W g => W ++ [F g W]) W).getD (W.length + k) d = F gs[k] (snocAt F gs W k)
  | [], _, _, hk => by simp at hk
  | g :: gs, W, 0, _ => by
    rw [List.foldl_cons, snoc_prefix F d gs _ _ (by rw [List.length_append]; simp),
      Nat.add_zero, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
    rfl
  | g :: gs, W, k + 1, hk => by
    have hk' : k < gs.length := by simpa using hk
    have h := snoc_get F d gs (W ++ [F g W]) k hk'
    rw [List.length_append, List.length_singleton] at h
    rw [List.foldl_cons, show W.length + (k + 1) = W.length + 1 + k by omega, h]
    rfl

end snoc

/-! # The prime powers of the modulus -/

section primepowers

theorem dvd_iff_pp (m c : ℕ) (hm : m ≠ 0) :
    m ∣ c ↔ ∀ q ∈ m.primeFactors, q ^ m.factorization q ∣ c := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp
  · constructor
    · intro h q _
      exact (Nat.ordProj_dvd m q).trans h
    · intro h
      apply (Nat.factorization_le_iff_dvd hm hc.ne').mp
      intro p
      by_cases hp : p ∈ m.primeFactors
      · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hc.ne').mp (h p hp)
      · have : m.factorization p = 0 := by
          apply Finsupp.notMem_support_iff.mp
          rw [Nat.support_factorization]
          exact hp
        rw [this]
        exact Nat.zero_le _

/-- The primes of `m`, as a list. -/
noncomputable def qsL (m : ℕ) : List ℕ := m.primeFactors.toList

/-- Prime number `s` of `m` (2 beyond the list). -/
noncomputable def qAt (m s : ℕ) : ℕ := (qsL m).getD s 2

/-- Its exponent in `m`. -/
noncomputable def eAt (m s : ℕ) : ℕ := m.factorization (qAt m s)

theorem qAt_mem (m s : ℕ) (hs : s < (qsL m).length) : qAt m s ∈ m.primeFactors := by
  unfold qAt
  rw [List.getD_eq_getElem _ _ hs]
  exact Finset.mem_toList.mp (List.getElem_mem hs)

theorem qAt_prime (m s : ℕ) (hs : s < (qsL m).length) : (qAt m s).Prime :=
  Nat.prime_of_mem_primeFactors (qAt_mem m s hs)

theorem qAt_two_le (m s : ℕ) : 2 ≤ qAt m s := by
  by_cases hs : s < (qsL m).length
  · exact (qAt_prime m s hs).two_le
  · unfold qAt
    rw [List.getD_eq_default _ _ (by omega)]

theorem dvd_iff_list (m c : ℕ) (hm : m ≠ 0) :
    m ∣ c ↔ ∀ s < (qsL m).length, qAt m s ^ eAt m s ∣ c := by
  rw [dvd_iff_pp m c hm]
  constructor
  · intro h s hs
    exact h _ (qAt_mem m s hs)
  · intro h q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hq)
    have := h s hs
    unfold eAt qAt qsL at this
    rw [List.getD_eq_getElem _ _ hs] at this
    exact this

end primepowers

/-! # Depths -/

section depths

-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_8
open PEqualNP.CircuitLowerBounds

/-- The depth of a new gate from the depths so far. -/
def depF (g : Gate) (D : List ℕ) : ℕ := (g.inputs.map fun i => D.getD i 0).foldr max 0 + 1

private theorem wm__gh_jkivilin_5392a172_8 : True := trivial

theorem depths_eq (C : Circuit) (n : ℕ) :
    C.depths n = C.gates.foldl (fun D g => D ++ [depF g D]) (List.replicate n 0) := rfl

/-- The depth of wire `v`. -/
def dep (C : Circuit) (n v : ℕ) : ℕ := (C.depths n).getD v 0

theorem le_foldr_max (l : List ℕ) (a : ℕ) (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact (ih h').trans (le_max_right _ _)

theorem dep_input (C : Circuit) (n v : ℕ) (hv : v < n) : dep C n v = 0 := by
  unfold dep
  rw [depths_eq, snoc_prefix (fun g D => depF g D) 0 _ _ v (by simpa using hv)]
  simp [hv]

theorem dep_gate_pos (C : Circuit) (n k : ℕ) (hk : k < C.gates.length) : 1 ≤ dep C n (n + k) := by
  unfold dep
  rw [depths_eq]
  have h := snoc_get (fun g D => depF g D) 0 C.gates (List.replicate n 0) k hk
  rw [List.length_replicate] at h
  rw [h]
  unfold depF
  omega

/-- An earlier input of a gate has a smaller depth. -/
theorem dep_lt (C : Circuit) (n k i : ℕ) (hk : k < C.gates.length) (hi : i ∈ C.gates[k].inputs)
    (hlt : i < n + k) : dep C n i < dep C n (n + k) := by
  unfold dep
  rw [depths_eq]
  have h := snoc_get (fun g D => depF g D) 0 C.gates (List.replicate n 0) k hk
  rw [List.length_replicate] at h
  rw [h]
  have h2 := snoc_early (fun g D => depF g D) 0 C.gates (List.replicate n 0) k i hk.le
    (by rw [List.length_replicate]; exact hlt)
  rw [h2]
  unfold depF
  exact Nat.lt_succ_of_le (le_foldr_max _ _ (List.mem_map.mpr ⟨i, hi, rfl⟩))

end depths

/-! # The circuit with random gates -/

section randcircuit

open PEqualNP.CircuitLowerBounds

variable {w r : ℕ}

/-- All hash sets of a seed on a list of wires. -/
def hsets (σ : Seed w r) (D : List ℕ) : List (List ℕ) :=
  (List.finRange (w + 2)).flatMap (fun j => (List.finRange r).map (fun l => hashSet σ j l D))

/-- The inputs a gate at wire `v` really reads (earlier wires), without repetitions. -/
def effIn (ins : List ℕ) (v : ℕ) : List ℕ := (ins.filter (fun i => decide (i < v))).dedup

/-- The value of a gate with the random OR and AND, on the wire values so far. -/
def gateR (σ : Seed w r) (op : GateOp) (ins : List ℕ) (W : List Bool) : Bool :=
  match op with
  | GateOp.or => orApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))
  | GateOp.and => decide (∀ i ∈ ins, i < W.length) &&
      andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))
  | op => op.eval (ins.map fun i => W.getD i false)

/-- The house value of a gate on the wire values so far. -/
def gateH (op : GateOp) (ins : List ℕ) (W : List Bool) : Bool :=
  op.eval (ins.map fun i => W.getD i false)

def wiresR (σ : Seed w r) (gs : List Gate) (W : List Bool) : List Bool :=
  gs.foldl (fun W g => W ++ [gateR σ g.op g.inputs W]) W

def wiresH (gs : List Gate) (W : List Bool) : List Bool :=
  gs.foldl (fun W g => W ++ [gateH g.op g.inputs W]) W

theorem wiresH_eq (C : Circuit) (x : List Bool) : C.wires x = wiresH C.gates x := rfl

/-- The seed gives the house value at every gate, along the house evaluation. -/
def agree (σ : Seed w r) : List Gate → List Bool → Prop
  | [], _ => True
  | g :: gs, W => gateR σ g.op g.inputs W = gateH g.op g.inputs W ∧
      agree σ gs (W ++ [gateH g.op g.inputs W])

theorem wiresR_of_agree (σ : Seed w r) : ∀ (gs : List Gate) (W : List Bool), agree σ gs W →
    wiresR σ gs W = wiresH gs W
  | [], _, _ => rfl
  | g :: gs, W, h => by
    show wiresR σ gs (W ++ [gateR σ g.op g.inputs W]) = wiresH gs (W ++ [gateH g.op g.inputs W])
    rw [h.1]
    exact wiresR_of_agree σ gs _ h.2

theorem mem_hsets (σ : Seed w r) (D : List ℕ) (j : Fin (w + 2)) (l : Fin r) :
    hashSet σ j l D ∈ hsets σ D := by
  unfold hsets
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩

theorem mem_effIn (ins : List ℕ) (v i : ℕ) : i ∈ effIn ins v ↔ i ∈ ins ∧ i < v := by
  unfold effIn
  rw [List.mem_dedup, List.mem_filter, decide_eq_true_iff]

theorem effIn_nodup (ins : List ℕ) (v : ℕ) : (effIn ins v).Nodup := List.nodup_dedup _

theorem filter_none_len {α : Type} (l : List α) (p : α → Bool) (h : ∀ a ∈ l, p a = false) :
    (l.filter p).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  rw [h a ha]
  simp

open Classical in
/-- An OR gate: the seeds on which the random gate differs from the house gate. -/
theorem or_bad (ins : List ℕ) (W : List Bool) (hw : ∀ i ∈ ins, i < W.length → i + 1 < 2 ^ w) :
    8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
      gateR σ GateOp.or ins W ≠ gateH GateOp.or ins W)).card ≤ 7 ^ r * Fintype.card (Seed w r) := by
  by_cases hex : ∃ i ∈ effIn ins W.length, W.getD i false = true
  · refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
      (bad_seed_bound w r (effIn ins W.length) (fun i => W.getD i false) (effIn_nodup _ _)
        (fun i hi => hw i ((mem_effIn _ _ _).mp hi).1 ((mem_effIn _ _ _).mp hi).2) hex)
    intro σ hσ
    have hne := (Finset.mem_filter.mp hσ).2
    have hH : gateH GateOp.or ins W = true := by
      obtain ⟨i, hi, hv⟩ := hex
      show (ins.map fun i => W.getD i false).any id = true
      rw [List.any_eq_true]
      exact ⟨W.getD i false, List.mem_map.mpr ⟨i, ((mem_effIn _ _ _).mp hi).1, rfl⟩, hv⟩
    have hR : orApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length)) = false := by
      have h1 : gateR σ GateOp.or ins W ≠ true := by rw [← hH]; exact hne
      exact Bool.eq_false_iff.mpr h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j l => ?_⟩
    unfold orApprox at hR
    rw [List.any_eq_false] at hR
    have h2 := hR _ (mem_hsets σ _ j l)
    by_contra hc
    exact h2 (decide_eq_true hc)
  · have hall : ∀ i ∈ ins, W.getD i false = false := by
      intro i hi
      by_cases hv : i < W.length
      · by_contra hc
        exact hex ⟨i, (mem_effIn _ _ _).mpr ⟨hi, hv⟩, by simpa using hc⟩
      · rw [List.getD_eq_default _ _ (by omega)]
    have hempty : (Finset.univ.filter (fun σ : Seed w r =>
        gateR σ GateOp.or ins W ≠ gateH GateOp.or ins W)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hne
      apply hne
      have hH : gateH GateOp.or ins W = false := by
        show (ins.map fun i => W.getD i false).any id = false
        rw [List.any_eq_false]
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        rw [hall i hi]
        simp
      rw [hH]
      show orApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length)) = false
      unfold orApprox
      rw [List.any_eq_false]
      intro S hS
      unfold hsets at hS
      obtain ⟨j, _, hS'⟩ := List.mem_flatMap.mp hS
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hS'
      have h0 := filter_none_len (hashSet σ j l (effIn ins W.length)) (fun i => W.getD i false)
        (fun i hi => by
          unfold hashSet at hi
          exact hall i ((mem_effIn _ _ _).mp (List.mem_filter.mp hi).1).1)
      rw [h0]
      simp
    rw [hempty, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _

open Classical in
/-- An AND gate: the seeds on which the random gate differs from the house gate. -/
theorem and_bad (ins : List ℕ) (W : List Bool) (hw : ∀ i ∈ ins, i < W.length → i + 1 < 2 ^ w) :
    8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
      gateR σ GateOp.and ins W ≠ gateH GateOp.and ins W)).card
      ≤ 7 ^ r * Fintype.card (Seed w r) := by
  have hempty_of : (∀ σ : Seed w r, gateR σ GateOp.and ins W = gateH GateOp.and ins W) →
      8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
        gateR σ GateOp.and ins W ≠ gateH GateOp.and ins W)).card
        ≤ 7 ^ r * Fintype.card (Seed w r) := by
    intro h
    have : (Finset.univ.filter (fun σ : Seed w r =>
        gateR σ GateOp.and ins W ≠ gateH GateOp.and ins W)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hne
      exact hne (h σ)
    rw [this, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  by_cases hfwd : ∀ i ∈ ins, i < W.length
  · by_cases hex : ∃ i ∈ effIn ins W.length, (!W.getD i false) = true
    · refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
        (bad_seed_bound w r (effIn ins W.length) (fun i => !W.getD i false) (effIn_nodup _ _)
          (fun i hi => hw i ((mem_effIn _ _ _).mp hi).1 ((mem_effIn _ _ _).mp hi).2) hex)
      intro σ hσ
      have hne := (Finset.mem_filter.mp hσ).2
      have hH : gateH GateOp.and ins W = false := by
        obtain ⟨i, hi, hv⟩ := hex
        show (ins.map fun i => W.getD i false).all id = false
        rw [List.all_eq_false]
        refine ⟨W.getD i false, List.mem_map.mpr ⟨i, ((mem_effIn _ _ _).mp hi).1, rfl⟩, ?_⟩
        simpa using hv
      have hR : gateR σ GateOp.and ins W = true := by
        cases hb : gateR σ GateOp.and ins W
        · exact absurd (hb.trans hH.symm) hne
        · rfl
      have hA : andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length)) = true := by
        have : (decide (∀ i ∈ ins, i < W.length) &&
            andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))) = true := hR
        exact (Bool.and_eq_true _ _ ▸ this).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j l => ?_⟩
      unfold andApprox at hA
      rw [List.all_eq_true] at hA
      exact of_decide_eq_true (hA _ (mem_hsets σ _ j l))
    · apply hempty_of
      intro σ
      have hall : ∀ i ∈ ins, W.getD i false = true := by
        intro i hi
        by_contra hc
        exact hex ⟨i, (mem_effIn _ _ _).mpr ⟨hi, hfwd i hi⟩, by simpa using hc⟩
      have hH : gateH GateOp.and ins W = true := by
        show (ins.map fun i => W.getD i false).all id = true
        rw [List.all_eq_true]
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact hall i hi
      rw [hH]
      show (decide (∀ i ∈ ins, i < W.length) &&
        andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))) = true
      rw [Bool.and_eq_true]
      refine ⟨decide_eq_true hfwd, ?_⟩
      unfold andApprox
      rw [List.all_eq_true]
      intro S hS
      unfold hsets at hS
      obtain ⟨j, _, hS'⟩ := List.mem_flatMap.mp hS
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hS'
      have h0 := filter_none_len (hashSet σ j l (effIn ins W.length))
        (fun i => !W.getD i false)
        (fun i hi => by
          unfold hashSet at hi
          rw [hall i ((mem_effIn _ _ _).mp (List.mem_filter.mp hi).1).1]
          rfl)
      rw [h0]
-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_9
      simp
  · apply hempty_of
    intro σ
    have hH : gateH GateOp.and ins W = false := by
      rw [not_forall] at hfwd
      obtain ⟨i, hi⟩ := hfwd
      rw [Classical.not_imp] at hi
      show (ins.map fun i => W.getD i false).all id = false
      rw [List.all_eq_false]
      refine ⟨W.getD i false, List.mem_map.mpr ⟨i, hi.1, rfl⟩, ?_⟩
      rw [List.getD_eq_default _ _ (by omega)]
      simp
    rw [hH]
    show (decide (∀ i ∈ ins, i < W.length) &&
      andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))) = false
    rw [decide_eq_false hfwd]
    rfl

open Classical in
/-- Any gate: the seeds on which the random gate differs from the house gate. -/
theorem gate_bad (op : GateOp) (ins : List ℕ) (W : List Bool)
    (hw : ∀ i ∈ ins, i < W.length → i + 1 < 2 ^ w) :
    8 ^ r * (Finset.univ.filter (fun σ : Seed w r => gateR σ op ins W ≠ gateH op ins W)).card
      ≤ 7 ^ r * Fintype.card (Seed w r) := by
  have triv : (∀ σ : Seed w r, gateR σ op ins W = gateH op ins W) →
      8 ^ r * (Finset.univ.filter (fun σ : Seed w r => gateR σ op ins W ≠ gateH op ins W)).card
        ≤ 7 ^ r * Fintype.card (Seed w r) := by
    intro h
    have : (Finset.univ.filter (fun σ : Seed w r => gateR σ op ins W ≠ gateH op ins W)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hne
      exact hne (h σ)
    rw [this, Finset.card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  cases op with
  | and => exact and_bad ins W hw
  | or => exact or_bad ins W hw
  | not => exact triv (fun _ => rfl)
  | mod m => exact triv (fun _ => rfl)
  | maj => exact triv (fun _ => rfl)

open Classical in
/-- The union bound: the seeds that disagree with the house evaluation somewhere. -/
theorem agree_bad : ∀ (gs : List Gate) (W : List Bool), W.length + gs.length ≤ 2 ^ w →
    8 ^ r * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ gs W)).card
      ≤ gs.length * (7 ^ r * Fintype.card (Seed w r))
  | [], W, _ => by
    have : (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ [] W)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ h
      exact h trivial
    rw [this]
    simp
  | g :: gs, W, hlen => by
    rw [List.length_cons] at hlen
    have h1 := gate_bad (w := w) (r := r) g.op g.inputs W (fun i _ hi => by omega)
    have h2 := agree_bad gs (W ++ [gateH g.op g.inputs W]) (by
      rw [List.length_append, List.length_singleton]; omega)
    have hsub : (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ (g :: gs) W))
        ⊆ (Finset.univ.filter (fun σ : Seed w r => gateR σ g.op g.inputs W ≠ gateH g.op g.inputs W))
          ∪ (Finset.univ.filter (fun σ : Seed w r =>
            ¬ agree σ gs (W ++ [gateH g.op g.inputs W]))) := by
      intro σ hσ
      have hn := (Finset.mem_filter.mp hσ).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hg : gateR σ g.op g.inputs W = gateH g.op g.inputs W
      · exact Or.inr ⟨Finset.mem_univ _, fun ha => hn ⟨hg, ha⟩⟩
      · exact Or.inl ⟨Finset.mem_univ _, hg⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [List.length_cons, Nat.succ_mul]
    calc 8 ^ r * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ (g :: gs) W)).card
        ≤ 8 ^ r * ((Finset.univ.filter (fun σ : Seed w r =>
            gateR σ g.op g.inputs W ≠ gateH g.op g.inputs W)).card
          + (Finset.univ.filter (fun σ : Seed w r =>
            ¬ agree σ gs (W ++ [gateH g.op g.inputs W]))).card) := Nat.mul_le_mul_left _ hc
      _ = 8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
            gateR σ g.op g.inputs W ≠ gateH g.op g.inputs W)).card
          + 8 ^ r * (Finset.univ.filter (fun σ : Seed w r =>
            ¬ agree σ gs (W ++ [gateH g.op g.inputs W]))).card := Nat.mul_add _ _ _
      _ ≤ 7 ^ r * Fintype.card (Seed w r) + gs.length * (7 ^ r * Fintype.card (Seed w r)) :=
          Nat.add_le_add h1 h2
      _ = gs.length * (7 ^ r * Fintype.card (Seed w r)) + 7 ^ r * Fintype.card (Seed w r) :=
          Nat.add_comm _ _

end randcircuit

/-! # The wires, their truth values and their forms -/

section model

open PEqualNP.CircuitLowerBounds

/-- A wire: a seed, a house wire, and a sub-index (0: the gate's value; `s + 1`: prime power
number `s` of the modulus divides the number of true inputs). -/
abbrev Wr (w r : ℕ) := Seed w r × ℕ × ℕ

variable (m n : ℕ) (C : Circuit) {w r : ℕ}

/-- The gate at a wire. -/
def gAt (v : ℕ) : Gate := C.gates.getD (v - n) ⟨GateOp.maj, []⟩

private theorem wm__gh_jkivilin_5392a172_9 : True := trivial

theorem gAt_eq (k : ℕ) (hk : k < C.gates.length) : gAt n C (n + k) = C.gates[k] := by
  unfold gAt
  rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hk]

/-- The value of a house wire under a seed. -/
def uMain (σ : Seed w r) (x : List Bool) (v : ℕ) : Bool := (wiresR σ C.gates x).getD v false

/-- The earlier inputs of a gate, with repetitions, as wires. -/
def inW (σ : Seed w r) (ins : List ℕ) (v : ℕ) : List (Wr w r) :=
  (ins.filter (fun i => decide (i < v))).map (fun i => (σ, i, 0))

def isMod : GateOp → Bool
  | GateOp.mod _ => true
  | _ => false

/-- The truth value of every wire. -/
noncomputable def uAll (x : List Bool) : Wr w r → Bool
  | (σ, v, 0) => uMain C σ x v
  | (σ, v, s + 1) =>
    decide (n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length) &&
      decide (qAt m s ^ eAt m s ∣
        ((inW σ (gAt n C v).inputs v).filter (fun k => uMain C k.1 x k.2.1)).length)

/-- The hash sets of a gate, as wires. -/
def setsW (σ : Seed w r) (ins : List ℕ) (v : ℕ) : List (List (Wr w r)) :=
  (hsets σ (effIn ins v)).map (fun S => S.map (fun k => ((σ, k, 0) : Wr w r)))

/-- The form of a gate's value. -/
noncomputable def mainForm (t : ℕ) (σ : Seed w r) (v : ℕ) (ins : List ℕ) :
    GateOp → Form (Wr w r)
  | GateOp.mod _ => prodF ((List.range (qsL m).length).map (fun s => Form.var ((σ, v, s + 1) : Wr w r)))
  | GateOp.not =>
    match ins with
    | [] => Form.one
    | i0 :: _ => if i0 < v then Form.sub1 (Form.var ((σ, i0, 0) : Wr w r)) else Form.one
  | GateOp.or => orForm t (setsW σ ins v)
  | GateOp.and => if ∀ k ∈ ins, k < v then andForm t (setsW σ ins v) else []
  | GateOp.maj => []

/-- The form of a wire. -/
noncomputable def gForm (t : ℕ) : Wr w r → Form (Wr w r)
  | (σ, v, 0) =>
    if n ≤ v ∧ v < n + C.gates.length then mainForm m t σ v (gAt n C v).inputs (gAt n C v).op
    else []
  | (σ, v, s + 1) =>
    if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length then
      ppForm (qAt m s) (eAt m s) t (inW σ (gAt n C v).inputs v)
    else []

/-- A gate wire's value is the random gate on the values of the earlier wires. -/
theorem uMain_gate (σ : Seed w r) (x : List Bool) (hx : x.length = n) (k : ℕ)
    (hk : k < C.gates.length) :
    ∃ W : List Bool, W.length = n + k ∧ (∀ j, j < n + k → W.getD j false = uMain C σ x j) ∧
      uMain C σ x (n + k) = gateR σ C.gates[k].op C.gates[k].inputs W := by
  refine ⟨snocAt (fun g W => gateR σ g.op g.inputs W) C.gates x k, ?_, ?_, ?_⟩
  · rw [snocAt_length _ _ _ _ hk.le, hx]
  · intro j hj
    unfold uMain wiresR
    rw [snoc_early (fun g W => gateR σ g.op g.inputs W) false C.gates x k j hk.le
      (by rw [hx]; exact hj)]
  · unfold uMain wiresR
    have := snoc_get (fun g W => gateR σ g.op g.inputs W) false C.gates x k hk
    rw [hx] at this
    exact this

/-- The number of true inputs of a gate, read on the earlier wires. -/
theorem count_inW (σ : Seed w r) (x : List Bool) (ins : List ℕ) (v : ℕ) (W : List Bool)
    (hW : W.length = v) (hWv : ∀ j, j < v → W.getD j false = uMain C σ x j) :
    (ins.map fun i => W.getD i false).count true
      = ((inW σ ins v).filter (fun k => uMain C k.1 x k.2.1)).length := by
  unfold inW
  rw [List.filter_map, List.length_map, List.filter_filter]
  induction ins with
  | nil => rfl
  | cons i ins ih =>
    rw [List.map_cons, List.count_cons, ih, List.filter_cons]
    by_cases hi : i < v
    · rw [hWv i hi]
      cases h : uMain C σ x i <;> simp [h, hi]
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [hi]

theorem filter_len_map {α β : Type} (f : α → β) (S : List α) (u : β → Bool) (u' : α → Bool)
    (h : ∀ k ∈ S, u (f k) = u' k) : ((S.map f).filter u).length = (S.filter u').length := by
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro k hk
  exact h k hk

theorem approx_transfer {α β : Type} (f : α → β) (Ss : List (List α)) (u : β → Bool)
    (u' : α → Bool) (h : ∀ S ∈ Ss, ∀ k ∈ S, u (f k) = u' k) :
    orApprox u (Ss.map (fun S => S.map f)) = orApprox u' Ss ∧
      andApprox u (Ss.map (fun S => S.map f)) = andApprox u' Ss := by
  induction Ss with
  | nil => exact ⟨rfl, rfl⟩
  | cons S Ss ih =>
    have hS := filter_len_map f S (fun i => u i) (fun i => u' i) (h S List.mem_cons_self)
    have hS' := filter_len_map f S (fun i => !u i) (fun i => !u' i)
      (fun k hk => by rw [h S List.mem_cons_self k hk])
    obtain ⟨i1, i2⟩ := ih (fun T hT => h T (List.mem_cons_of_mem _ hT))
    unfold orApprox at i1 ⊢
    unfold andApprox at i2 ⊢
    rw [List.map_cons, List.any_cons, List.all_cons, List.any_cons, List.all_cons, hS, hS',
      i1, i2]
    exact ⟨rfl, rfl⟩

theorem mem_hsets_sub (σ : Seed w r) (D : List ℕ) (S : List ℕ) (hS : S ∈ hsets σ D) (k : ℕ)
    (hk : k ∈ S) : k ∈ D := by
  unfold hsets at hS
  obtain ⟨j, _, hS'⟩ := List.mem_flatMap.mp hS
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hS'
  unfold hashSet at hk
  exact (List.mem_filter.mp hk).1

variable {m n C}

/-- A sub-wire: its form has its value modulo a power of its prime. -/
theorem gForm_val_sub (x : List Bool) (σ : Seed w r) (v s t : ℕ) :
    ((qAt m s : ℤ) ^ 2 ^ t) ∣ Form.val (gForm m n C t (σ, v, s + 1)) (uAll m n C x)
      - (if uAll m n C x (σ, v, s + 1) = true then 1 else 0) := by
  by_cases hc : n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length
  · have e1 : gForm m n C t (σ, v, s + 1)
        = ppForm (qAt m s) (eAt m s) t (inW σ (gAt n C v).inputs v) := by
      show (if _ then _ else _) = _
      rw [ifp _ _ hc]
    have h := val_ppForm (qAt m s) (qAt_prime m s hc.2.2.2) (eAt m s) t
      (inW σ (gAt n C v).inputs v) (uAll m n C x)
    have e2 : (inW σ (gAt n C v).inputs v).filter (fun k => uAll m n C x k)
        = (inW σ (gAt n C v).inputs v).filter (fun k => uMain C k.1 x k.2.1) := by
      apply List.filter_congr
      intro k hk
      unfold inW at hk
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
      rfl
    have e3 : uAll m n C x (σ, v, s + 1) = decide (qAt m s ^ eAt m s ∣
        ((inW σ (gAt n C v).inputs v).filter (fun k => uMain C k.1 x k.2.1)).length) := by
      show (decide _ && decide _) = _
      rw [decide_eq_true hc, Bool.true_and]
    rw [e1, e3, ← e2]
    by_cases hd : qAt m s ^ eAt m s ∣
        ((inW σ (gAt n C v).inputs v).filter (fun k => uAll m n C x k)).length
    · rw [ifp _ _ hd] at h
      rw [ifp _ _ (decide_eq_true hd)]
      exact h
    · rw [ifn _ _ hd] at h
      rw [ifn _ _ (by rw [decide_eq_false hd]; simp)]
      exact h
  · have e1 : gForm m n C t (σ, v, s + 1) = [] := by
-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_10
      show (if _ then _ else _) = _
      rw [ifn _ _ hc]
    have e3 : uAll m n C x (σ, v, s + 1) = false := by
      show (decide _ && decide _) = _
      rw [decide_eq_false hc, Bool.false_and]
    rw [e1, e3, val_nil]
    simp

/-- A gate's value wire: its form has its value modulo a power of two (exactly, for NOT and
for MOD gates). -/
theorem gForm_val_main (hm : m ≠ 0)
    (hops : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp))
    (x : List Bool) (hx : x.length = n) (σ : Seed w r) (v t : ℕ) (hv : n ≤ v) :
    ((2 : ℤ) ^ 2 ^ t) ∣ Form.val (gForm m n C t (σ, v, 0)) (uAll m n C x)
      - (if uAll m n C x (σ, v, 0) = true then 1 else 0) := by
  have eU : uAll m n C x (σ, v, 0) = uMain C σ x v := rfl
  rw [eU]
  by_cases hg : v < n + C.gates.length
  · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
    have hk : k < C.gates.length := by omega
    obtain ⟨W, hWl, hWv, hu⟩ := uMain_gate n C σ x hx k hk
    have hop := hops C.gates[k] (List.getElem_mem hk)
    have hgk := gAt_eq n C k hk
    obtain ⟨op, ins, hgdef⟩ : ∃ op ins, C.gates[k] = ⟨op, ins⟩ := ⟨_, _, rfl⟩
    rw [hgdef] at hu hop hgk
    have eF : gForm m n C t (σ, n + k, 0) = mainForm m t σ (n + k) ins op := by
      show (if _ then _ else _) = _
      rw [ifp _ _ ⟨by omega, by omega⟩, hgk]
    rw [eF, hu]
    have htr := approx_transfer (fun k' => ((σ, k', 0) : Wr w r)) (hsets σ (effIn ins (n + k)))
      (uAll m n C x) (fun i => W.getD i false)
      (fun S hS k' hk' => by
        have := (mem_effIn _ _ _).mp (mem_hsets_sub σ _ S hS k' hk')
        show uMain C σ x k' = _
        rw [hWv k' this.2])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl | rfl
    · -- AND
      show _ ∣ Form.val (if ∀ k' ∈ ins, k' < n + k then andForm t (setsW σ ins (n + k)) else [])
        (uAll m n C x) - (if (decide (∀ i ∈ ins, i < W.length) &&
          andApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length))) = true then 1 else 0)
      rw [hWl]
      by_cases hall : ∀ k' ∈ ins, k' < n + k
      · rw [ifp _ _ hall, decide_eq_true hall, Bool.true_and, ← htr.2]
        exact val_andForm t _ _
      · rw [ifn _ _ hall, decide_eq_false hall, Bool.false_and, val_nil]
        simp
    · -- OR
      show _ ∣ Form.val (orForm t (setsW σ ins (n + k))) (uAll m n C x)
        - (if orApprox (fun i => W.getD i false) (hsets σ (effIn ins W.length)) = true then 1 else 0)
      rw [hWl, ← htr.1]
      exact val_orForm t _ _
    · -- NOT
      cases ins with
      | nil =>
        show _ ∣ Form.val (Form.one : Form (Wr w r)) (uAll m n C x) - _
        rw [val_one]
        show _ ∣ (1 : ℤ) - (if (!(([] : List Bool).headD false)) = true then 1 else 0)
        simp
      | cons i0 rest =>
        show _ ∣ Form.val (if i0 < n + k then Form.sub1 (Form.var ((σ, i0, 0) : Wr w r))
          else Form.one) (uAll m n C x) - (if (!(W.getD i0 false)) = true then 1 else 0)
        by_cases hi : i0 < n + k
        · rw [ifp _ _ hi, val_sub1, val_var, hWv i0 hi]
          show _ ∣ (1 : ℤ) - (if uMain C σ x i0 = true then 1 else 0) - _
          cases uMain C σ x i0 <;> simp
        · rw [ifn _ _ hi, val_one, List.getD_eq_default _ _ (by omega)]
          simp
    · -- MOD m
      show _ ∣ Form.val (prodF ((List.range (qsL m).length).map
        (fun s => Form.var ((σ, n + k, s + 1) : Wr w r)))) (uAll m n C x)
        - (if decide ((ins.map fun i => W.getD i false).count true % m = 0) = true then 1 else 0)
      have hprod := prod_congr_mod (0 : ℤ) (fun s => Form.var ((σ, n + k, s + 1) : Wr w r))
        (fun s => uAll m n C x (σ, n + k, s + 1)) (uAll m n C x) (List.range (qsL m).length)
        (fun s _ => by rw [val_var, sub_self])
      have hval := eq_of_sub_eq_zero (zero_dvd_iff.mp hprod)
      rw [hval, count_inW C σ x ins (n + k) W hWl hWv]
      have hsub : ∀ s, s < (qsL m).length → uAll m n C x (σ, n + k, s + 1)
          = decide (qAt m s ^ eAt m s ∣
            ((inW σ ins (n + k)).filter (fun k' => uMain C k'.1 x k'.2.1)).length) := by
        intro s hs
        show (decide _ && decide _) = _
        rw [hgk]
        rw [decide_eq_true (show n ≤ n + k ∧ n + k < n + C.gates.length ∧
          isMod (GateOp.mod m) = true ∧ s < (qsL m).length from ⟨by omega, by omega, rfl, hs⟩),
          Bool.true_and]
      have hiff : (monTrue (fun s => uAll m n C x (σ, n + k, s + 1)) (List.range (qsL m).length)
          = true) ↔ ((inW σ ins (n + k)).filter (fun k' => uMain C k'.1 x k'.2.1)).length % m = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero, dvd_iff_list m _ hm]
        unfold monTrue
        rw [List.all_eq_true]
        constructor
        · intro h s hs
          have := h s (List.mem_range.mpr hs)
          rw [hsub s hs] at this
          exact of_decide_eq_true this
        · intro h s hs
          have hs' := List.mem_range.mp hs
          rw [hsub s hs']
          exact decide_eq_true (h s hs')
      by_cases hd : ((inW σ ins (n + k)).filter (fun k' => uMain C k'.1 x k'.2.1)).length % m = 0
      · rw [ifp _ _ (hiff.mpr hd), ifp _ _ (decide_eq_true hd), sub_self]
        exact dvd_zero _
      · rw [ifn _ _ (fun hc => hd (hiff.mp hc)), ifn _ _ (by rw [decide_eq_false hd]; simp),
          sub_self]
        exact dvd_zero _
  · have e1 : gForm m n C t (σ, v, 0) = [] := by
      show (if _ then _ else _) = _
      rw [ifn _ _ (fun hc => hg hc.2)]
    have e2 : uMain C σ x v = false := by
      unfold uMain wiresR
      rw [List.getD_eq_default _ _ (by rw [snoc_length, hx]; omega)]
    rw [e1, e2, val_nil]
    simp

end model

/-! # Ranks -/

section ranks

open PEqualNP.CircuitLowerBounds

variable (m n : ℕ) (C : Circuit) {w r : ℕ}

/-- The offset of a gate's value wire inside its depth: after the prime-power wires. -/
def kOff (P : ℕ) : GateOp → ℕ
  | GateOp.mod _ => P
  | GateOp.and => P + 1
  | GateOp.or => P + 1
  | GateOp.not => P + 2
  | GateOp.maj => P + 2

private theorem wm__gh_jkivilin_5392a172_10 : True := trivial

theorem kOff_bounds (P : ℕ) (op : GateOp) : P ≤ kOff P op ∧ kOff P op ≤ P + 2 := by
  cases op <;> simp [kOff]

/-- The rank of a wire: 0 for the inputs; for a gate, its depth and its kind. -/
noncomputable def rkW : Wr w r → ℕ
  | (_, v, 0) =>
    if v < n then 0
    else if v < n + C.gates.length then
      (dep C n v - 1) * ((qsL m).length + 3) + kOff (qsL m).length (gAt n C v).op + 1
    else (qsL m).length + 1
  | (_, v, s + 1) =>
    if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length then
      (dep C n v - 1) * ((qsL m).length + 3) + s + 1
    else 1

/-- The prime of a rank. -/
noncomputable def qfW (ρ : ℕ) : ℕ :=
  if (ρ - 1) % ((qsL m).length + 3) < (qsL m).length then
    qAt m ((ρ - 1) % ((qsL m).length + 3))
  else 2

theorem qfW_two_le (ρ : ℕ) : 2 ≤ qfW m ρ := by
  unfold qfW
  split
  · exact qAt_two_le m _
  · exact le_refl _

/-- An earlier input of a gate has rank at most the gate's depth floor. -/
theorem rk_input_le (σ : Seed w r) (k i : ℕ) (hk : k < C.gates.length)
    (hi : i ∈ C.gates[k].inputs) (hlt : i < n + k) :
    rkW m n C ((σ, i, 0) : Wr w r) ≤ (dep C n (n + k) - 1) * ((qsL m).length + 3) := by
  show (if i < n then 0 else if i < n + C.gates.length then _ else _) ≤ _
  by_cases h1 : i < n
  · rw [ifp _ _ h1]
    exact Nat.zero_le _
  · rw [ifn _ _ h1, ifp _ _ (by omega)]
    obtain ⟨k', rfl⟩ : ∃ k', i = n + k' := ⟨i - n, by omega⟩
    have hk' : k' < C.gates.length := by omega
    have hd := dep_lt C n k (n + k') hk hi hlt
    have hp := dep_gate_pos C n k' hk'
    have hb := (kOff_bounds (qsL m).length (gAt n C (n + k')).op).2
    have e : (dep C n (n + k') - 1) * ((qsL m).length + 3) + ((qsL m).length + 3)
        = dep C n (n + k') * ((qsL m).length + 3) := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have h2 : dep C n (n + k') * ((qsL m).length + 3)
        ≤ (dep C n (n + k) - 1) * ((qsL m).length + 3) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Every wire of a form has a smaller rank than the form's own wire. -/
theorem gForm_rank (t : ℕ) (i : Wr w r) :
    (gForm m n C t i).wiresIn (fun k => rkW m n C k < rkW m n C i) := by
  obtain ⟨σ, v, s⟩ := i
  cases s with
  | zero =>
    by_cases hc : n ≤ v ∧ v < n + C.gates.length
    · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
      have hk : k < C.gates.length := by omega
      have hgk := gAt_eq n C k hk
      have eF : gForm m n C t (σ, n + k, 0)
          = mainForm m t σ (n + k) (gAt n C (n + k)).inputs (gAt n C (n + k)).op := by
        show (if _ then _ else _) = _
        rw [ifp _ _ hc]
      have eR : rkW m n C ((σ, n + k, 0) : Wr w r) = (dep C n (n + k) - 1) * ((qsL m).length + 3)
          + kOff (qsL m).length (gAt n C (n + k)).op + 1 := by
        show (if _ then _ else if _ then _ else _) = _
        rw [ifn _ _ (by omega), ifp _ _ hc.2]
      rw [eF, eR]
      have hin : ∀ i' ∈ (gAt n C (n + k)).inputs, i' < n + k →
          rkW m n C ((σ, i', 0) : Wr w r) ≤ (dep C n (n + k) - 1) * ((qsL m).length + 3) :=
        fun i' hi hl => rk_input_le m n C σ k i' hk (hgk ▸ hi) hl
      have hsets : ∀ T ∈ setsW σ (gAt n C (n + k)).inputs (n + k), ∀ j ∈ T,
          rkW m n C j ≤ (dep C n (n + k) - 1) * ((qsL m).length + 3) := by
        intro T hT j hj
        unfold setsW at hT
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hj
        have := (mem_effIn _ _ _).mp (mem_hsets_sub σ _ S hS k' hk')
        exact hin k' this.1 this.2
      have hmain : ∀ (op : GateOp) (ins : List ℕ), (gAt n C (n + k)).op = op →
          (gAt n C (n + k)).inputs = ins →
          (mainForm m t σ (n + k) ins op).wiresIn (fun k' => rkW m n C k'
            < (dep C n (n + k) - 1) * ((qsL m).length + 3) + kOff (qsL m).length op + 1) := by
        intro op ins hop hins
        rw [hins] at hin hsets
        have hb := (kOff_bounds (qsL m).length op).1
        cases op with
        | mod m' =>
          refine wiresIn_prodF _ _ (fun F hF => ?_)
          obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hF
          have hs'' := List.mem_range.mp hs'
          refine wiresIn_var _ _ ?_
          show (if _ then _ else _) < _
          rw [ifp _ _ ⟨hc.1, hc.2, by rw [hop]; rfl, hs''⟩]
          show _ < _ + (qsL m).length + 1
          omega
        | not =>
          cases ins with
          | nil => exact wiresIn_one _
          | cons i0 rest =>
            show Form.wiresIn (if i0 < n + k then Form.sub1 (Form.var ((σ, i0, 0) : Wr w r))
              else Form.one) _
            by_cases hi : i0 < n + k
            · rw [ifp _ _ hi]
              refine wiresIn_sub1 _ _ (wiresIn_var _ _ ?_)
              have := hin i0 List.mem_cons_self hi
              omega
            · rw [ifn _ _ hi]
              exact wiresIn_one _
        | or =>
          refine wiresIn_orForm _ t _ (fun T hT j hj => ?_)
          have := hsets T hT j hj
          omega
        | and =>
          show Form.wiresIn (if ∀ k' ∈ ins, k' < n + k then andForm t (setsW σ ins (n + k))
            else []) _
-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_11
          by_cases hall : ∀ k' ∈ ins, k' < n + k
          · rw [ifp _ _ hall]
            refine wiresIn_andForm _ t _ (fun T hT j hj => ?_)
            have := hsets T hT j hj
            omega
          · rw [ifn _ _ hall]
            exact wiresIn_nil _
        | maj => exact wiresIn_nil _
      exact hmain _ _ rfl rfl
    · have eF : gForm m n C t (σ, v, 0) = [] := by
        show (if _ then _ else _) = _
        rw [ifn _ _ hc]
      rw [eF]
      exact wiresIn_nil _
  | succ s =>
    by_cases hc : n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧
        s < (qsL m).length
    · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
      have hk : k < C.gates.length := by omega
      have hgk := gAt_eq n C k hk
      have eF : gForm m n C t (σ, n + k, s + 1)
          = ppForm (qAt m s) (eAt m s) t (inW σ (gAt n C (n + k)).inputs (n + k)) := by
        show (if _ then _ else _) = _
        rw [ifp _ _ hc]
      have eR : rkW m n C ((σ, n + k, s + 1) : Wr w r)
          = (dep C n (n + k) - 1) * ((qsL m).length + 3) + s + 1 := by
        show (if _ then _ else _) = _
        rw [ifp _ _ hc]
      rw [eF, eR]
      refine wiresIn_ppForm _ _ _ _ _ (fun j hj => ?_)
      unfold inW at hj
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hj
      have hm' := List.mem_filter.mp hi'
      have := rk_input_le m n C σ k i' hk (hgk ▸ hm'.1) (of_decide_eq_true hm'.2)
      omega
    · have eF : gForm m n C t (σ, v, s + 1) = [] := by
        show (if _ then _ else _) = _
        rw [ifn _ _ hc]
      rw [eF]
      exact wiresIn_nil _

/-- The congruence that the elimination asks for, with the prime of the wire's rank. -/
theorem gForm_congr (hm : m ≠ 0)
    (hops : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp))
    (x : List Bool) (hx : x.length = n) (t : ℕ) (i : Wr w r) (h1 : 1 ≤ rkW m n C i) :
    ((qfW m (rkW m n C i) : ℤ) ^ 2 ^ t) ∣ Form.val (gForm m n C t i) (uAll m n C x)
      - (if uAll m n C x i = true then 1 else 0) := by
  obtain ⟨σ, v, s⟩ := i
  cases s with
  | zero =>
    have hv : n ≤ v := by
      by_contra hlt
      have : rkW m n C ((σ, v, 0) : Wr w r) = 0 := by
        show (if _ then _ else _) = _
        rw [ifp _ _ (by omega)]
      omega
    have hq : qfW m (rkW m n C ((σ, v, 0) : Wr w r)) = 2 := by
      have hr : rkW m n C ((σ, v, 0) : Wr w r) = (if v < n + C.gates.length then
          (dep C n v - 1) * ((qsL m).length + 3) + kOff (qsL m).length (gAt n C v).op + 1
          else (qsL m).length + 1) := by
        show (if _ then _ else _) = _
        rw [ifn _ _ (by omega)]
      rw [hr]
      unfold qfW
      by_cases hg : v < n + C.gates.length
      · rw [ifp _ _ hg, Nat.add_sub_cancel, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by have := (kOff_bounds (qsL m).length (gAt n C v).op).2; omega)]
        rw [ifn _ _ (by have := (kOff_bounds (qsL m).length (gAt n C v).op).1; omega)]
      · rw [ifn _ _ hg, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega)]
        rw [ifn _ _ (by omega)]
    rw [hq]
    exact_mod_cast gForm_val_main hm hops x hx σ v t hv
  | succ s =>
    by_cases hc : n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧
        s < (qsL m).length
    · have hq : qfW m (rkW m n C ((σ, v, s + 1) : Wr w r)) = qAt m s := by
        have hr : rkW m n C ((σ, v, s + 1) : Wr w r)
            = (dep C n v - 1) * ((qsL m).length + 3) + s + 1 := by
          show (if _ then _ else _) = _
          rw [ifp _ _ hc]
        rw [hr]
        unfold qfW
        rw [Nat.add_sub_cancel, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega), ifp _ _ hc.2.2.2]
      rw [hq]
      exact gForm_val_sub x σ v s t
    · have e1 : gForm m n C t (σ, v, s + 1) = [] := by
        show (if _ then _ else _) = _
        rw [ifn _ _ hc]
      have e3 : uAll m n C x (σ, v, s + 1) = false := by
        show (decide _ && decide _) = _
        rw [decide_eq_false hc, Bool.false_and]
      rw [e1, e3, val_nil]
      simp

end ranks

/-! # The top form over all seeds, and the majority -/

section top

open PEqualNP.CircuitLowerBounds

variable (m n : ℕ) (C : Circuit) (w r : ℕ)

/-- The number of seeds whose random circuit accepts: one monomial per seed. -/
noncomputable def topForm : Form (Wr w r) :=
  (Finset.univ : Finset (Seed w r)).toList.map (fun σ => ((1 : ℤ), [((σ, C.output, 0) : Wr w r)]))

private theorem wm__gh_jkivilin_5392a172_11 : True := trivial

theorem toList_filter_len {α : Type} [DecidableEq α] (s : Finset α) (p : α → Bool) :
    (s.toList.filter p).length = (s.filter (fun a => p a = true)).card := by
  rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList s).filter _), List.toFinset_filter,
    Finset.toList_toFinset]

open Classical in
theorem val_topForm (x : List Bool) :
    Form.val (topForm C w r) (uAll m n C x)
      = ((Finset.univ.filter (fun σ : Seed w r => uMain C σ x C.output = true)).card : ℤ) := by
  unfold topForm
  have key : ∀ L : List (Seed w r),
      Form.val (L.map (fun σ => ((1 : ℤ), [((σ, C.output, 0) : Wr w r)]))) (uAll m n C x)
        = ((L.filter (fun σ => uMain C σ x C.output)).length : ℤ) := by
    intro L
    induction L with
    | nil => rfl
    | cons σ L ih =>
      rw [List.map_cons, val_cons, ih, List.filter_cons]
      have e : monTrue (uAll m n C x) [((σ, C.output, 0) : Wr w r)] = uMain C σ x C.output := by
        simp [monTrue, uAll]
      rw [e]
      cases uMain C σ x C.output <;> simp
      ring
  rw [key, toList_filter_len]

theorem topForm_norm : Form.norm (topForm C w r) = Fintype.card (Seed w r) := by
  unfold topForm
  have key : ∀ L : List (Seed w r),
      Form.norm (L.map (fun σ => ((1 : ℤ), [((σ, C.output, 0) : Wr w r)]))) = L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons σ L ih =>
      rw [List.map_cons, norm_cons, ih, List.length_cons]
      simp
      ring
  rw [key, Finset.length_toList, Finset.card_univ]

theorem topForm_length : (topForm C w r).length = Fintype.card (Seed w r) := by
  unfold topForm
  rw [List.length_map, Finset.length_toList, Finset.card_univ]

theorem topForm_deg : (topForm C w r).degLe 1 := by
  intro p hp
  unfold topForm at hp
  obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hp
  simp

/-- With `r = 6 k` trials and `4 · size < 2^k`, the bad seeds are under a quarter. -/
theorem seven_eight (k : ℕ) : 2 ^ k * 7 ^ (6 * k) ≤ 8 ^ (6 * k) := by
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (by norm_num) k

open Classical in
/-- The majority over the seeds is the circuit's value. -/
theorem majority (x : List Bool) (hx : x.length = n) (k : ℕ) (hr : r = 6 * k)
    (hk : 4 * C.gates.length < 2 ^ k) (hw : n + C.gates.length ≤ 2 ^ w) :
    C.eval x = decide (Fintype.card (Seed w r)
      < 2 * (Finset.univ.filter (fun σ : Seed w r => uMain C σ x C.output = true)).card) := by
  have hbad := agree_bad (w := w) (r := r) C.gates x (by rw [hx]; exact hw)
  have h78 := seven_eight k
  rw [← hr] at h78
  have hSpos : 0 < Fintype.card (Seed w r) := Fintype.card_pos
  have h7 : 0 < 7 ^ r := Nat.pow_pos (by norm_num)
  -- four times the bad seeds are fewer than all
  have hquarter : 4 * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ C.gates x)).card
      < Fintype.card (Seed w r) := by
    have h1 : 8 ^ r * (4 * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ C.gates x)).card)
        ≤ 4 * C.gates.length * (7 ^ r * Fintype.card (Seed w r)) := by
      calc 8 ^ r * (4 * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ C.gates x)).card)
          = 4 * (8 ^ r * (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ C.gates x)).card) := by
            ring
        _ ≤ 4 * (C.gates.length * (7 ^ r * Fintype.card (Seed w r))) :=
            Nat.mul_le_mul_left _ hbad
        _ = 4 * C.gates.length * (7 ^ r * Fintype.card (Seed w r)) := by ring
    have h2 : 4 * C.gates.length * (7 ^ r * Fintype.card (Seed w r))
        < 2 ^ k * (7 ^ r * Fintype.card (Seed w r)) :=
      Nat.mul_lt_mul_of_pos_right hk (Nat.mul_pos h7 hSpos)
    have h3 : 2 ^ k * (7 ^ r * Fintype.card (Seed w r)) ≤ 8 ^ r * Fintype.card (Seed w r) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ h78
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3))
  -- on agreeing seeds the output is the house value
  have hgood : ∀ σ : Seed w r, agree σ C.gates x → uMain C σ x C.output = C.eval x := by
    intro σ hσ
    unfold uMain
    rw [wiresR_of_agree σ C.gates x hσ]
    rfl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Seed w r))) (fun σ => agree σ C.gates x)
  rw [Finset.card_univ] at hsplit
  cases hev : C.eval x
  · symm
    apply decide_eq_false
    have hsub : (Finset.univ.filter (fun σ : Seed w r => uMain C σ x C.output = true))
        ⊆ (Finset.univ.filter (fun σ : Seed w r => ¬ agree σ C.gates x)) := by
      intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ha => ?_⟩
      have := hgood σ ha
      rw [(Finset.mem_filter.mp hσ).2, hev] at this
      cases this
    have := Finset.card_le_card hsub
    omega
  · symm
    apply decide_eq_true
    have hsub : (Finset.univ.filter (fun σ : Seed w r => agree σ C.gates x))
        ⊆ (Finset.univ.filter (fun σ : Seed w r => uMain C σ x C.output = true)) := by
      intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hgood σ (Finset.mem_filter.mp hσ).2, hev]
    have := Finset.card_le_card hsub
    omega

end top

/-! # One bound for all gate forms -/

section gatebounds

open PEqualNP.CircuitLowerBounds

/-- The base of the bounds. -/
def Bb (m s : ℕ) : ℕ := 5 * (2 + (s + 1) ^ (m * m))

/-- The bound for the norm and for the number of monomials of a gate form. -/
def nbW (m s ρ0 t : ℕ) : ℕ := Bb m s ^ (3 ^ t * (m + ρ0 + 1))

/-- The bound for the monomial size of a gate form. -/
def dbW (m ρ0 P t : ℕ) : ℕ := 3 ^ t * (m * (m * m) + ρ0 + P + 1)

theorem Bb_ge (m s : ℕ) : 10 ≤ Bb m s := by unfold Bb; omega

theorem nbW_mono (m s ρ0 : ℕ) : Monotone (nbW m s ρ0) := by
  intro a b hab
  unfold nbW
  exact Nat.pow_le_pow_right (by have := Bb_ge m s; omega)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hab))

theorem dbW_mono (m ρ0 P : ℕ) : Monotone (dbW m ρ0 P) := by
  intro a b hab
  unfold dbW
-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_12
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hab)

private theorem wm__gh_jkivilin_5392a172_12 : True := trivial

theorem nbW_ge (m s ρ0 t : ℕ) : 2 ≤ nbW m s ρ0 t := by
  unfold nbW
  have h3 : 1 ≤ 3 ^ t * (m + ρ0 + 1) := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
  calc 2 ≤ Bb m s ^ 1 := by rw [pow_one]; have := Bb_ge m s; omega
    _ ≤ Bb m s ^ (3 ^ t * (m + ρ0 + 1)) :=
      Nat.pow_le_pow_right (by have := Bb_ge m s; omega) h3

theorem dbW_ge (m ρ0 P t : ℕ) : 1 ≤ dbW m ρ0 P t := by
  unfold dbW
  exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)

theorem succ_pow_ge (a e : ℕ) (he : 1 ≤ e) : a ^ e + 1 ≤ (a + 1) ^ e :=
  Nat.pow_lt_pow_left (Nat.lt_succ_self a) (by omega)

/-- The numbers of a prime-power form are below the common bound. -/
theorem pp_num (c K s m ρ0 t : ℕ) (hc : c ≤ 5) (hK : K ≤ s) :
    ((c * (1 + (K + 1) ^ (m * m))) ^ 3 ^ t) ^ m ≤ nbW m s ρ0 t := by
  unfold nbW
  rw [← pow_mul]
  have hb : c * (1 + (K + 1) ^ (m * m)) ≤ Bb m s := by
    unfold Bb
    have h1 : (K + 1) ^ (m * m) ≤ (s + 1) ^ (m * m) := Nat.pow_le_pow_left (by omega) _
    calc c * (1 + (K + 1) ^ (m * m)) ≤ 5 * (1 + (K + 1) ^ (m * m)) := Nat.mul_le_mul_right _ hc
      _ ≤ 5 * (2 + (s + 1) ^ (m * m)) := Nat.mul_le_mul_left _ (by omega)
  exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by have := Bb_ge m s; omega)
    (Nat.mul_le_mul_left _ (by omega)))

/-- The numbers of a random form are below the common bound. -/
theorem rand_num (c K s m ρ ρ0 t : ℕ) (hc : c ≤ 5) (hK : K ≤ s) (hm : 1 ≤ m) (hρ : ρ ≤ ρ0) :
    1 + (1 + (c * (1 + K)) ^ 3 ^ t) ^ ρ ≤ nbW m s ρ0 t := by
  unfold nbW
  have h3 : 1 ≤ 3 ^ t := Nat.pow_pos (by norm_num)
  have hs1 : s + 1 ≤ (s + 1) ^ (m * m) := Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) _
  have hb : c * (1 + K) + 1 ≤ Bb m s := by
    unfold Bb
    have : c * (1 + K) ≤ 5 * (s + 1) := Nat.mul_le_mul hc (by omega)
    omega
  have h1 : 1 + (c * (1 + K)) ^ 3 ^ t ≤ Bb m s ^ 3 ^ t := by
    have := succ_pow_ge (c * (1 + K)) (3 ^ t) h3
    exact (by omega : 1 + (c * (1 + K)) ^ 3 ^ t ≤ (c * (1 + K) + 1) ^ 3 ^ t).trans
      (Nat.pow_le_pow_left hb _)
  have hX : 2 ≤ Bb m s ^ 3 ^ t :=
    calc 2 ≤ Bb m s ^ 1 := by rw [pow_one]; have := Bb_ge m s; omega
      _ ≤ Bb m s ^ 3 ^ t := Nat.pow_le_pow_right (by have := Bb_ge m s; omega) h3
  have h2 : (1 + (c * (1 + K)) ^ 3 ^ t) ^ ρ ≤ (Bb m s ^ 3 ^ t) ^ ρ0 :=
    (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) hρ)
  have h4 : 1 + (Bb m s ^ 3 ^ t) ^ ρ0 ≤ (Bb m s ^ 3 ^ t) ^ (ρ0 + 1) := by
    rw [pow_succ]
    have hp : 1 ≤ (Bb m s ^ 3 ^ t) ^ ρ0 := Nat.pow_pos (by omega)
    nlinarith
  calc 1 + (1 + (c * (1 + K)) ^ 3 ^ t) ^ ρ ≤ 1 + (Bb m s ^ 3 ^ t) ^ ρ0 := by omega
    _ ≤ (Bb m s ^ 3 ^ t) ^ (ρ0 + 1) := h4
    _ = Bb m s ^ (3 ^ t * (ρ0 + 1)) := by rw [← pow_mul]
    _ ≤ Bb m s ^ (3 ^ t * (m + ρ0 + 1)) :=
      Nat.pow_le_pow_right (by have := Bb_ge m s; omega) (Nat.mul_le_mul_left _ (by omega))

variable {w r : ℕ}

theorem hsets_length (σ : Seed w r) (D : List ℕ) : (hsets σ D).length = (w + 2) * r := by
  unfold hsets
  rw [List.length_flatMap]
  simp

theorem hsets_len_le (σ : Seed w r) (D : List ℕ) (S : List ℕ) (hS : S ∈ hsets σ D) :
    S.length ≤ D.length := by
  unfold hsets at hS
  obtain ⟨j, _, hS'⟩ := List.mem_flatMap.mp hS
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hS'
  unfold hashSet
  exact List.length_filter_le _ _

theorem effIn_len (ins : List ℕ) (v : ℕ) : (effIn ins v).length ≤ ins.length := by
  unfold effIn
  exact ((List.dedup_sublist _).length_le).trans (List.length_filter_le _ _)

theorem nil_bounds {ι : Type} (a b c : ℕ) :
    Form.norm ([] : Form ι) ≤ a ∧ Form.degLe ([] : Form ι) b ∧ ([] : Form ι).length ≤ c :=
  ⟨Nat.zero_le _, fun p hp => by simp at hp, Nat.zero_le _⟩

theorem degLe_one {ι : Type} (E : ℕ) : (Form.one : Form ι).degLe E := by
  intro p hp
  simp [Form.one] at hp
  rw [hp]
  exact Nat.zero_le _

/-- Every gate form is within the common bound. -/
theorem gForm_bounds (m n : ℕ) (C : Circuit) (hm : m ≠ 0) (s : ℕ)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ s) (t : ℕ) (i : Wr w r) :
    Form.norm (gForm m n C t i) ≤ nbW m s ((w + 2) * r) t ∧
      (gForm m n C t i).degLe (dbW m ((w + 2) * r) (qsL m).length t) ∧
      (gForm m n C t i).length ≤ nbW m s ((w + 2) * r) t := by
  have h3 : 1 ≤ 3 ^ t := Nat.pow_pos (by norm_num)
  have hn2 := nbW_ge m s ((w + 2) * r) t
  have hd1 := dbW_ge m ((w + 2) * r) (qsL m).length t
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  obtain ⟨σ, v, sub⟩ := i
  cases sub with
  | zero =>
    by_cases hc : n ≤ v ∧ v < n + C.gates.length
    · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
      have hk : k < C.gates.length := by omega
      have hgk := gAt_eq n C k hk
      have eF : gForm m n C t (σ, n + k, 0)
          = mainForm m t σ (n + k) (gAt n C (n + k)).inputs (gAt n C (n + k)).op := by
        show (if _ then _ else _) = _
        rw [ifp _ _ hc]
      rw [eF]
      have hins : (gAt n C (n + k)).inputs.length ≤ s := by
        rw [hgk]
        exact hfan _ (List.getElem_mem hk)
      generalize (gAt n C (n + k)).inputs = ins at hins
      have hsetsK : ∀ S ∈ setsW σ ins (n + k), S.length ≤ s := by
        intro S hS
        unfold setsW at hS
        obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
        rw [List.length_map]
        exact ((hsets_len_le σ _ T hT).trans (effIn_len ins (n + k))).trans hins
      have hsetsL : (setsW σ ins (n + k)).length ≤ (w + 2) * r := by
        unfold setsW
        rw [List.length_map, hsets_length]
      have hrb := rand_bounds t (setsW σ ins (n + k)) s ((w + 2) * r) hsetsK hsetsL
      have hnum5 := rand_num 5 s s m ((w + 2) * r) ((w + 2) * r) t (le_refl _) (le_refl _) hm1
        (le_refl _)
      have hnum2 := rand_num 2 s s m ((w + 2) * r) ((w + 2) * r) t (by norm_num) (le_refl _) hm1
        (le_refl _)
      have hdr : (w + 2) * r * 3 ^ t ≤ dbW m ((w + 2) * r) (qsL m).length t := by
        unfold dbW
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      cases (gAt n C (n + k)).op with
      | mod m' =>
        have eM : mainForm m t σ (n + k) ins (GateOp.mod m') = prodF ((List.range (qsL m).length).map
            (fun s' => Form.var ((σ, n + k, s' + 1) : Wr w r))) := rfl
        rw [eM]
        have a := norm_prodF ((List.range (qsL m).length).map
          (fun s' => Form.var ((σ, n + k, s' + 1) : Wr w r))) 1 (fun F hF => by
            obtain ⟨s', _, rfl⟩ := List.mem_map.mp hF
            rw [norm_var])
        have b := degLe_prodF ((List.range (qsL m).length).map
          (fun s' => Form.var ((σ, n + k, s' + 1) : Wr w r))) 1 (fun F hF => by
            obtain ⟨s', _, rfl⟩ := List.mem_map.mp hF
            exact degLe_var _)
        have c := length_prodF ((List.range (qsL m).length).map
          (fun s' => Form.var ((σ, n + k, s' + 1) : Wr w r))) 1 (fun F hF => by
            obtain ⟨s', _, rfl⟩ := List.mem_map.mp hF
            simp [Form.var])
        rw [one_pow] at a c
        rw [List.length_map, List.length_range, Nat.mul_one] at b
        refine ⟨by omega, degLe_mono _ _ _ b ?_, by omega⟩
        unfold dbW
        exact (by omega : (qsL m).length ≤ m * (m * m) + (w + 2) * r + (qsL m).length + 1).trans
          (Nat.le_mul_of_pos_left _ h3)
      | not =>
        cases ins with
        | nil =>
          have eM : mainForm m t σ (n + k) [] GateOp.not = (Form.one : Form (Wr w r)) := rfl
          rw [eM]
          exact ⟨by rw [norm_one]; omega, degLe_one _, (by show 1 ≤ _; omega)⟩
        | cons i0 rest =>
          have eM : mainForm m t σ (n + k) (i0 :: rest) GateOp.not
              = (if i0 < n + k then Form.sub1 (Form.var ((σ, i0, 0) : Wr w r))
                else Form.one) := rfl
          rw [eM]
          by_cases hi : i0 < n + k
          · rw [ifp _ _ hi]
            refine ⟨by rw [norm_sub1, norm_var]; omega,
              degLe_mono _ _ _ (degLe_sub1 _ _ (degLe_var _)) hd1, ?_⟩
            rw [length_sub1]
            show 1 + 1 ≤ _
            omega
          · rw [ifn _ _ hi]
            exact ⟨by rw [norm_one]; omega, degLe_one _, (by show 1 ≤ _; omega)⟩
      | or =>
        have eM : mainForm m t σ (n + k) ins GateOp.or = orForm t (setsW σ ins (n + k)) := rfl
        rw [eM]
        exact ⟨hrb.1.1.trans hnum5, degLe_mono _ _ _ hrb.1.2.1 hdr, hrb.1.2.2.trans hnum2⟩
      | and =>
        have eM : mainForm m t σ (n + k) ins GateOp.and
            = (if ∀ k' ∈ ins, k' < n + k then andForm t (setsW σ ins (n + k)) else []) := rfl
        rw [eM]
        by_cases hall : ∀ k' ∈ ins, k' < n + k
        · rw [ifp _ _ hall]
          exact ⟨hrb.2.1.trans hnum5, degLe_mono _ _ _ hrb.2.2.1 hdr, hrb.2.2.2.trans hnum2⟩
        · rw [ifn _ _ hall]
          exact nil_bounds _ _ _
      | maj => exact nil_bounds _ _ _
    · have eF : gForm m n C t (σ, v, 0) = [] := by
        show (if _ then _ else _) = _
        rw [ifn _ _ hc]
      rw [eF]
      exact nil_bounds _ _ _
  | succ sub =>
    by_cases hc : n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧
        sub < (qsL m).length
    · obtain ⟨k, rfl⟩ : ∃ k, v = n + k := ⟨v - n, by omega⟩
      have hk : k < C.gates.length := by omega
      have hgk := gAt_eq n C k hk
      have eF : gForm m n C t (σ, n + k, sub + 1)
          = ppForm (qAt m sub) (eAt m sub) t (inW σ (gAt n C (n + k)).inputs (n + k)) := by
        show (if _ then _ else _) = _
        rw [ifp _ _ hc]
      rw [eF]
      have hI : (inW σ (gAt n C (n + k)).inputs (n + k)).length ≤ s := by
        unfold inW
        rw [List.length_map, hgk]
        exact (List.length_filter_le _ _).trans (hfan _ (List.getElem_mem hk))
      have hqp := qAt_prime m sub hc.2.2.2
      have hqm := qAt_mem m sub hc.2.2.2
      have hqe : qAt m sub ^ eAt m sub ≤ m :=
        Nat.le_of_dvd hm1 (Nat.ordProj_dvd m (qAt m sub))
      have he : 1 ≤ eAt m sub :=
        hqp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hqm)
      obtain ⟨a, b, c⟩ := ppForm_bounds (qAt m sub) (eAt m sub) t
        (inW σ (gAt n C (n + k)).inputs (n + k)) m hqp.two_le hqe he
      refine ⟨a.trans (pp_num 5 _ s m _ t (le_refl _) hI), degLe_mono _ _ _ b ?_,
        c.trans (pp_num 2 _ s m _ t (by norm_num) hI)⟩
      unfold dbW
      calc m * (3 ^ t * (m * m)) = 3 ^ t * (m * (m * m)) := by ring
        _ ≤ 3 ^ t * (m * (m * m) + (w + 2) * r + (qsL m).length + 1) :=
          Nat.mul_le_mul_left _ (by omega)
    · have eF : gForm m n C t (σ, v, sub + 1) = [] := by
        show (if _ then _ else _) = _
        rw [ifn _ _ hc]
      rw [eF]
      exact nil_bounds _ _ _

end gatebounds

/-! # The conversion, with the measures as an iterated triple -/

section core

open PEqualNP.CircuitLowerBounds

/-- The measures of the final form: `R` steps from (number of seeds, 1, number of seeds). -/
noncomputable def trF (m s w r R : ℕ) : ℕ × ℕ × ℕ :=
  (bstep (nbW m s ((w + 2) * r)) (dbW m ((w + 2) * r) (qsL m).length)
    (nbW m s ((w + 2) * r)))^[R]
    (Fintype.card (Seed w r), 1, Fintype.card (Seed w r))

theorem rk_zero (m n : ℕ) (C : Circuit) {w r : ℕ} (k : Wr w r) (h : rkW m n C k = 0) :
    k.2.2 = 0 ∧ k.2.1 < n := by
  obtain ⟨σ, v, s⟩ := k
  cases s with
  | zero =>
    refine ⟨rfl, ?_⟩
    by_contra hv
    have : rkW m n C ((σ, v, 0) : Wr w r)
-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_13
        = (if v < n + C.gates.length then
            (dep C n v - 1) * ((qsL m).length + 3) + kOff (qsL m).length (gAt n C v).op + 1
          else (qsL m).length + 1) := by
      show (if _ then _ else _) = _
      rw [ifn _ _ hv]
    rw [this] at h
    split at h <;> omega
  | succ s =>
    exfalso
    have : rkW m n C ((σ, v, s + 1) : Wr w r)
        = (if n ≤ v ∧ v < n + C.gates.length ∧ isMod (gAt n C v).op = true ∧ s < (qsL m).length
          then (dep C n v - 1) * ((qsL m).length + 3) + s + 1 else 1) := rfl
    rw [this] at h
    split at h <;> omega

open Classical in
/-- The conversion: a symmetric function of the number of true monomials, with the measures
given by `trF`. -/
theorem bt_core (m n s : ℕ) (C : Circuit) (hm : 1 ≤ m)
    (hops : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp))
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ s) (hsize : C.gates.length ≤ s)
    (k w r : ℕ) (hr : r = 6 * k) (hk : 4 * s < 2 ^ k) (hw : n + s ≤ 2 ^ w) (R : ℕ)
    (hR : dep C n C.output * ((qsL m).length + 3) + (qsL m).length + 1 ≤ R) :
    ∃ (mons : List (Finset (Fin n))) (pred : ℕ → Bool),
      mons.length ≤ (trF m s w r R).2.2 * (2 * (trF m s w r R).1 + 1) ∧
      (∀ t ∈ mons, t.card ≤ (trF m s w r R).2.1) ∧
      ∀ x : Fin n → Bool,
        pred ((mons.filter (fun t => decide (∀ i ∈ t, x i = true))).length)
          = C.eval (List.ofFn x) := by
  have hm0 : m ≠ 0 := by omega
  -- the elimination
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → ℕ → Wr w r → Form (Wr w r), G = fun _ t i => gForm m n C t i :=
    ⟨_, rfl⟩
  have hGrank : ∀ ρ t i, rkW m n C i = ρ → ∀ p ∈ G ρ t i, ∀ k' ∈ p.2, rkW m n C k' < ρ := by
    intro ρ t i hρ
    subst hρ
    rw [hGdef]
    exact gForm_rank m n C t i
  have htop : Form.rankLe (rkW m n C) (topForm C w r) R := by
    intro p hp k' hk'
    unfold topForm at hp
    obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hp
    have : k' = (σ, C.output, 0) := by simpa using hk'
    rw [this]
    show (if C.output < n then 0 else if C.output < n + C.gates.length then _ else _) ≤ R
    split
    · exact Nat.zero_le _
    · split
      · have hb := (kOff_bounds (qsL m).length (gAt n C C.output).op).2
        have h1 : (dep C n C.output - 1) * ((qsL m).length + 3)
            ≤ dep C n C.output * ((qsL m).length + 3) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have h2 : 1 ≤ dep C n C.output := by
          obtain ⟨k', hk'⟩ : ∃ k', C.output = n + k' := ⟨C.output - n, by omega⟩
          rw [hk']
          exact dep_gate_pos C n k' (by omega)
        have h3 : (dep C n C.output - 1) * ((qsL m).length + 3) + ((qsL m).length + 3)
            = dep C n C.output * ((qsL m).length + 3) := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        omega
      · omega
  obtain ⟨E, hEdef⟩ : ∃ E, E = elimF (rkW m n C) G R (topForm C w r) := ⟨_, rfl⟩
  have hE0 : Form.rankLe (rkW m n C) E 0 := by
    rw [hEdef]
    exact elim_rank (rkW m n C) G hGrank R _ htop
  have hbd := elim_bounds (rkW m n C) G (nbW m s ((w + 2) * r))
    (dbW m ((w + 2) * r) (qsL m).length) (nbW m s ((w + 2) * r))
    (nbW_mono _ _ _) (dbW_mono _ _ _) (nbW_mono _ _ _)
    (fun t => by have := nbW_ge m s ((w + 2) * r) t; omega) (fun t => dbW_ge _ _ _ t)
    (fun t => by have := nbW_ge m s ((w + 2) * r) t; omega)
    (fun ρ t i => by rw [hGdef]; exact gForm_bounds m n C hm0 s hfan t i)
    R (topForm C w r) (Fintype.card (Seed w r), 1, Fintype.card (Seed w r))
    (le_of_eq (topForm_norm C w r)) (topForm_deg C w r) (le_of_eq (topForm_length C w r))
  rw [← hEdef] at hbd
  obtain ⟨hnorm, hdeg, hlen⟩ := hbd
  -- the monomials
  let gmap : Wr w r → Option (Fin n) :=
    fun k' => if h : k'.2.1 < n then some ⟨k'.2.1, h⟩ else none
  obtain ⟨M, hMdef⟩ : ∃ M : ℤ, M = 2 * ((trF m s w r R).1 : ℤ) + 1 := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hMdef]; positivity
  refine ⟨monsOf gmap M E, fun c => decide ((Fintype.card (Seed w r) : ℤ)
    < 2 * elimσ (rkW m n C) (qfW m) G R (topForm C w r) (cres M (c : ℤ))), ?_, ?_, ?_⟩
  · refine (monsOf_length gmap M hMpos E).trans (Nat.mul_le_mul hlen (le_of_eq ?_))
    rw [hMdef]
    have : (2 * ((trF m s w r R).1 : ℤ) + 1) = ((2 * (trF m s w r R).1 + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]
  · exact monsOf_card gmap M E _ hdeg
  · intro x
    have hxl : (List.ofFn x).length = n := List.length_ofFn
    have hg : ∀ p ∈ E, ∀ k' ∈ p.2, ∃ i, gmap k' = some i ∧ uAll m n C (List.ofFn x) k' = x i := by
      intro p hp k' hk'
      obtain ⟨h0, hv⟩ := rk_zero m n C k' (Nat.le_zero.mp (hE0 p hp k' hk'))
      obtain ⟨σ, v, sub⟩ := k'
      simp only at h0 hv
      subst h0
      refine ⟨⟨v, hv⟩, ?_, ?_⟩
      · simp [gmap, hv]
      · show uMain C σ (List.ofFn x) v = _
        unfold uMain wiresR
        rw [snoc_prefix (fun (g' : Gate) W => gateR σ g'.op g'.inputs W) false _ _ v
            (by rw [hxl]; exact hv),
          List.getD_eq_getElem _ _ (by rw [hxl]; exact hv), List.getElem_ofFn]
    have hcnt := monsOf_count gmap M hMpos (uAll m n C (List.ofFn x)) x E hg
    have hsmall : 2 * |Form.val E (uAll m n C (List.ofFn x))| < M := by
      have h1 := abs_val_le E (uAll m n C (List.ofFn x))
      have h2 : |Form.val E (uAll m n C (List.ofFn x))| ≤ ((trF m s w r R).1 : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h1.trans hnorm
      rw [hMdef]
      linarith
    have hcres := cres_eq M _ _ hcnt hsmall
    have hval := elim_val (rkW m n C) (qfW m) G (uAll m n C (List.ofFn x)) (qfW_two_le m)
      (fun ρ t i hρ h1 => by
        subst hρ
        rw [hGdef]
        exact gForm_congr m n C hm0 hops (List.ofFn x) hxl t i h1)
      hGrank R (topForm C w r) htop
    rw [← hEdef] at hval
    have hmaj := majority n C w r (List.ofFn x) hxl k hr (by omega) (by omega)
    rw [hmaj]
    show decide _ = decide _
    rw [hcres, ← hval, val_topForm]
    congr 1
    apply propext
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h

end core

/-! # The numbers: from the iterated triple to `2^(L^e)` -/

section numbers

private theorem wm__gh_jkivilin_5392a172_13 : True := trivial

theorem three_pow_tOf (N a : ℕ) (h : N ≤ 2 ^ a) : 3 ^ tOf N ≤ 4 * (a + 2) ^ 2 := by
  have h1 : tOf N ≤ Nat.clog 2 (a + 2) := by
    unfold tOf
    apply Nat.clog_mono_right
    apply Nat.clog_le_of_le_pow
    have e : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
    have hp : 0 < 2 ^ a := Nat.pow_pos (by norm_num)
    omega
  have hc := Nat.pow_pred_clog_lt_self (b := 2) (x := a + 2) (by omega)
  have hpos : 1 ≤ Nat.clog 2 (a + 2) := Nat.clog_pos (by norm_num) (by omega)
  have e : 2 ^ Nat.clog 2 (a + 2) = 2 * 2 ^ (Nat.clog 2 (a + 2) - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  rw [Nat.pred_eq_sub_one] at hc
  have h2 : 2 ^ Nat.clog 2 (a + 2) ≤ 2 * (a + 2) := by omega
  calc 3 ^ tOf N ≤ 3 ^ Nat.clog 2 (a + 2) := Nat.pow_le_pow_right (by norm_num) h1
    _ ≤ 4 ^ Nat.clog 2 (a + 2) := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ Nat.clog 2 (a + 2)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2 * (a + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 4 * (a + 2) ^ 2 := by ring

/-- One step on the exponent. -/
def gS (Kc X : ℕ) : ℕ := X + X * (4 * (X + 2) ^ 2) * Kc

theorem stepX (m s ρ0 P β X : ℕ) (hB : Bb m s ≤ 2 ^ β) (st : ℕ × ℕ × ℕ)
    (h1 : st.1 ≤ 2 ^ X) (h2 : st.2.1 ≤ X) (h3 : st.2.2 ≤ 2 ^ X) :
    (bstep (nbW m s ρ0) (dbW m ρ0 P) (nbW m s ρ0) st).1
        ≤ 2 ^ gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X ∧
      (bstep (nbW m s ρ0) (dbW m ρ0 P) (nbW m s ρ0) st).2.1
        ≤ gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X ∧
      (bstep (nbW m s ρ0) (dbW m ρ0 P) (nbW m s ρ0) st).2.2
        ≤ 2 ^ gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X := by
  have hT := three_pow_tOf st.1 X h1
  have hnb : nbW m s ρ0 (tOf st.1) ^ st.2.1
      ≤ 2 ^ (X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := by
    unfold nbW
    calc (Bb m s ^ (3 ^ tOf st.1 * (m + ρ0 + 1))) ^ st.2.1
        ≤ ((2 ^ β) ^ (3 ^ tOf st.1 * (m + ρ0 + 1))) ^ st.2.1 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hB _) _
      _ = 2 ^ (β * (3 ^ tOf st.1 * (m + ρ0 + 1)) * st.2.1) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ 2 ^ (β * (4 * (X + 2) ^ 2 * (m + ρ0 + 1)) * X) :=
          Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hT)) h2)
      _ = 2 ^ (X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := by congr 1; ring
  have hsplit : gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X
      = X + X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)
        + X * (4 * (X + 2) ^ 2) * (m * (m * m) + ρ0 + P + 1) := by unfold gS; ring
  have hbig : ∀ a : ℕ, a ≤ 2 ^ X → a * nbW m s ρ0 (tOf st.1) ^ st.2.1
      ≤ 2 ^ gS ((m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1)) X := by
    intro a ha
    calc a * nbW m s ρ0 (tOf st.1) ^ st.2.1
        ≤ 2 ^ X * 2 ^ (X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := Nat.mul_le_mul ha hnb
      _ = 2 ^ (X + X * (4 * (X + 2) ^ 2) * ((m + ρ0 + 1) * β)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by rw [hsplit]; exact Nat.le_add_right _ _)
  refine ⟨hbig _ h1, ?_, hbig _ h3⟩
  show st.2.1 * dbW m ρ0 P (tOf st.1) ≤ _
  unfold dbW
  calc st.2.1 * (3 ^ tOf st.1 * (m * (m * m) + ρ0 + P + 1))
      ≤ X * (4 * (X + 2) ^ 2 * (m * (m * m) + ρ0 + P + 1)) :=
        Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ hT)
    _ = X * (4 * (X + 2) ^ 2) * (m * (m * m) + ρ0 + P + 1) := by ring
    _ ≤ _ := by rw [hsplit]; exact Nat.le_add_left _ _

/-! Bounds by powers of `L ≥ 2`. -/

theorem plC (L c : ℕ) (hL : 2 ≤ L) : c ≤ L ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hL c)

theorem plA (L a b i j : ℕ) (hL : 2 ≤ L) (ha : a ≤ L ^ i) (hb : b ≤ L ^ j) :
    a + b ≤ L ^ (i + j + 1) := by
  have h1 : L ^ i ≤ L ^ (i + j) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : L ^ j ≤ L ^ (i + j) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : L ^ (i + j + 1) = L ^ (i + j) * L := pow_succ _ _
  have h4 : L ^ (i + j) * 2 ≤ L ^ (i + j) * L := Nat.mul_le_mul_left _ hL
  omega

theorem plM (L a b i j : ℕ) (ha : a ≤ L ^ i) (hb : b ≤ L ^ j) : a * b ≤ L ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem plP (L a i k : ℕ) (ha : a ≤ L ^ i) : a ^ k ≤ L ^ (i * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha k

theorem plL (L : ℕ) : L ≤ L ^ 1 := by rw [pow_one]

/-- The exponent after one step. -/
def stepE (c1 j : ℕ) : ℕ := j + (j + (4 + (j + 2 + 1) * 2) + c1) + 1

theorem stepL (L Kc c1 X j : ℕ) (hL : 2 ≤ L) (hK : Kc ≤ L ^ c1) (hX : X ≤ L ^ j) :
    gS Kc X ≤ L ^ stepE c1 j := by
  unfold gS stepE
  exact plA L _ _ _ _ hL hX (plM L _ _ _ _ (plM L _ _ _ _ hX
    (plM L _ _ _ _ (plC L 4 hL) (plP L _ _ 2 (plA L _ _ _ _ hL hX (plC L 2 hL))))) hK)

/-- The measures after `R` steps, as powers of `L`. -/
theorem iter_bound (m s ρ0 P β L c1 : ℕ) (hL : 2 ≤ L) (hB : Bb m s ≤ 2 ^ β)
    (hK : (m + ρ0 + 1) * β + (m * (m * m) + ρ0 + P + 1) ≤ L ^ c1) :
    ∀ (R : ℕ) (st : ℕ × ℕ × ℕ) (j : ℕ), st.1 ≤ 2 ^ L ^ j → st.2.1 ≤ L ^ j → st.2.2 ≤ 2 ^ L ^ j →
      ((bstep (nbW m s ρ0) (dbW m ρ0 P) (nbW m s ρ0))^[R] st).1 ≤ 2 ^ L ^ (stepE c1)^[R] j ∧
      ((bstep (nbW m s ρ0) (dbW m ρ0 P) (nbW m s ρ0))^[R] st).2.1 ≤ L ^ (stepE c1)^[R] j ∧
      ((bstep (nbW m s ρ0) (dbW m ρ0 P) (nbW m s ρ0))^[R] st).2.2 ≤ 2 ^ L ^ (stepE c1)^[R] j
  | 0, _, _, h1, h2, h3 => ⟨h1, h2, h3⟩
  | R + 1, st, j, h1, h2, h3 => by
    obtain ⟨a, b, c⟩ := stepX m s ρ0 P β (L ^ j) hB st h1 h2 h3
    have hg := stepL L _ c1 (L ^ j) j hL hK (le_refl _)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact iter_bound m s ρ0 P β L c1 hL hB hK R _ _
      (a.trans (Nat.pow_le_pow_right (by norm_num) hg)) (b.trans hg)
      (c.trans (Nat.pow_le_pow_right (by norm_num) hg))

-- github.com/jkivilin/pequalnp-related-findings · beigel-tarui/BeigelTarui.lean · wm__gh_jkivilin_5392a172_14
private theorem wm__gh_jkivilin_5392a172_14 : True := trivial

theorem seed_card_le (w r : ℕ) : Fintype.card (Seed w r) ≤ 2 ^ (w * (w + 1) * r * (w + 2)) := by
  rw [Fintype.card_pi]
  have hj : ∀ j : Fin (w + 2), Fintype.card (Fin r → Fin j.val → Fin w → ZMod 2)
      ≤ 2 ^ (w * (w + 1) * r) := by
    intro j
    have e : Fintype.card (Fin r → Fin j.val → Fin w → ZMod 2) = ((2 ^ w) ^ j.val) ^ r := by
      simp [ZMod.card]
    rw [e]
    calc ((2 ^ w) ^ j.val) ^ r ≤ ((2 ^ w) ^ (w + 1)) ^ r :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (Nat.pow_pos (by norm_num))
            (by have := j.2; omega)) _
      _ = 2 ^ (w * (w + 1) * r) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
  calc ∏ j : Fin (w + 2), Fintype.card (Fin r → Fin j.val → Fin w → ZMod 2)
      ≤ ∏ _j : Fin (w + 2), 2 ^ (w * (w + 1) * r) := Finset.prod_le_prod (fun j _ => hj j)
    _ = 2 ^ (w * (w + 1) * r * (w + 2)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem Bb_le (m s L : ℕ) (hs : s + 1 ≤ 2 ^ L) : Bb m s ≤ 2 ^ (L * (m * m) + 5) := by
  unfold Bb
  have h1 : (s + 1) ^ (m * m) ≤ 2 ^ (L * (m * m)) :=
    (Nat.pow_le_pow_left hs (m * m)).trans (le_of_eq (pow_mul 2 L (m * m)).symm)
  have h2 : 1 ≤ (s + 1) ^ (m * m) := Nat.pow_pos (Nat.succ_pos s)
  rw [pow_add]
  norm_num
  omega

end numbers

/-! # The conversion theorem -/

section final

open PEqualNP.CircuitLowerBounds

theorem two_le_pow4 (L : ℕ) (hL : 2 ≤ L) : L + 2 ≤ L ^ 4 :=
  (plA L L 2 1 2 hL (plL L) (plC L 2 hL))

theorem rho_bound (L : ℕ) (hL : 2 ≤ L) : (L + 2) * (6 * (L + 2)) ≤ L ^ 14 :=
  plM L _ _ 4 10 (two_le_pow4 L hL) (plM L _ _ 6 4 (plC L 6 hL) (two_le_pow4 L hL))

theorem plA' (L a b i j k : ℕ) (hL : 2 ≤ L) (ha : a ≤ L ^ i) (hb : b ≤ L ^ j)
    (hk : i + j + 1 ≤ k) : a + b ≤ L ^ k :=
  (plA L a b i j hL ha hb).trans (Nat.pow_le_pow_right (by omega) hk)

theorem plM' (L a b i j k : ℕ) (hL : 2 ≤ L) (ha : a ≤ L ^ i) (hb : b ≤ L ^ j)
    (hk : i + j ≤ k) : a * b ≤ L ^ k :=
  (plM L a b i j ha hb).trans (Nat.pow_le_pow_right (by omega) hk)

theorem kc_bound (m P : ℕ) : ∃ c1 : ℕ, ∀ L : ℕ, 2 ≤ L →
    (m + (L + 2) * (6 * (L + 2)) + 1) * (L * (m * m) + 5)
      + (m * (m * m) + (L + 2) * (6 * (L + 2)) + P + 1) ≤ L ^ c1 := by
  refine ⟨(m + 17 + (m * m + 7)) + (m * (m * m) + P + 18) + 1, fun L hL => ?_⟩
  have hρ := rho_bound L hL
  have h1 : m + (L + 2) * (6 * (L + 2)) ≤ L ^ (m + 15) :=
    plA' L _ _ m 14 _ hL (plC L m hL) hρ (by omega)
  have hK1 : m + (L + 2) * (6 * (L + 2)) + 1 ≤ L ^ (m + 17) :=
    plA' L _ _ (m + 15) 1 _ hL h1 (plC L 1 hL) (by omega)
  have h2 : L * (m * m) ≤ L ^ (m * m + 1) :=
    plM' L _ _ 1 (m * m) _ hL (plL L) (plC L (m * m) hL) (by omega)
  have hβ : L * (m * m) + 5 ≤ L ^ (m * m + 7) :=
    plA' L _ _ (m * m + 1) 5 _ hL h2 (plC L 5 hL) (by omega)
  have h3 : m * (m * m) + (L + 2) * (6 * (L + 2)) ≤ L ^ (m * (m * m) + 15) :=
    plA' L _ _ (m * (m * m)) 14 _ hL (plC L (m * (m * m)) hL) hρ (by omega)
  have h4 : m * (m * m) + (L + 2) * (6 * (L + 2)) + P ≤ L ^ (m * (m * m) + P + 16) :=
    plA' L _ _ (m * (m * m) + 15) P _ hL h3 (plC L P hL) (by omega)
  have hK2 : m * (m * m) + (L + 2) * (6 * (L + 2)) + P + 1 ≤ L ^ (m * (m * m) + P + 18) :=
    plA' L _ _ (m * (m * m) + P + 16) 1 _ hL h4 (plC L 1 hL) (by omega)
  exact plA' L _ _ (m + 17 + (m * m + 7)) (m * (m * m) + P + 18) _ hL
    (plM' L _ _ (m + 17) (m * m + 7) _ hL hK1 hβ (le_refl _)) hK2 (le_refl _)

theorem seed_exp (L : ℕ) (hL : 2 ≤ L) : L * (L + 1) * (6 * (L + 2)) * (L + 2) ≤ L ^ 18 := by
  have h1 : L + 1 ≤ L ^ 3 := plA L L 1 1 1 hL (plL L) (plC L 1 hL)
  have h2 : L * (L + 1) ≤ L ^ 4 := plM L _ _ 1 3 (plL L) h1
  have h3 : 6 * (L + 2) ≤ L ^ 10 := plM L _ _ 6 4 (plC L 6 hL) (two_le_pow4 L hL)
  have h4 : L * (L + 1) * (6 * (L + 2)) ≤ L ^ 14 := plM L _ _ 4 10 h2 h3
  exact plM L _ _ 14 4 h4 (two_le_pow4 L hL)

/-- Beigel-Tarui on the house circuits: a circuit with AND, OR, NOT and MOD `m` gates, of
depth at most `d` and size and fan-in at most `s`, is a symmetric function of the number of
true monomials, with at most `2^(L^e)` monomials of at most `L^e` variables,
`L = clog 2 (s + n + 2)`. -/
theorem beigel_tarui : ∀ (m d : ℕ), 1 ≤ m → ∃ e : ℕ, ∀ (n s : ℕ) (C : Circuit),
    (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧
      g.inputs.length ≤ s ∧ ∀ u ∈ g.inputs, u < n + C.size) →
    C.output < n + C.size → C.size ≤ s → C.depth n ≤ d →
    ∃ (mons : List (Finset (Fin n))) (pred : ℕ → Bool),
      mons.length ≤ 2 ^ (Nat.clog 2 (s + n + 2) ^ e) ∧
      (∀ t ∈ mons, t.card ≤ Nat.clog 2 (s + n + 2) ^ e) ∧
      ∀ x : Fin n → Bool,
        pred ((mons.filter (fun t => decide (∀ i ∈ t, x i = true))).length)
          = C.eval (List.ofFn x) := by
  intro m d hm
  obtain ⟨c1, hc1⟩ := kc_bound m (qsL m).length
  refine ⟨(stepE c1)^[d * ((qsL m).length + 3) + (qsL m).length + 1] 18 + 2, ?_⟩
  intro n s C hgates _ hsize hdepth
  by_cases h0 : s + n = 0
  · obtain rfl : n = 0 := by omega
    obtain rfl : s = 0 := by omega
    have hg : C.gates = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hsize)
    refine ⟨[], fun _ => false, by simp, by simp, fun x => ?_⟩
    show false = C.eval (List.ofFn x)
    unfold Circuit.eval Circuit.wires
    rw [hg]
    simp
  · obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.clog 2 (s + n + 2) := ⟨_, rfl⟩
    rw [← hLdef]
    have hpow : s + n + 2 ≤ 2 ^ L := by rw [hLdef]; exact Nat.le_pow_clog (by norm_num) _
    have hL : 2 ≤ L := by
      by_contra hlt
      have h3 : 2 ^ L ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨mons, pred, h1, h2, h3⟩ := bt_core m n s C hm (fun g hg => (hgates g hg).1)
      (fun g hg => (hgates g hg).2.1) hsize (L + 2) L (6 * (L + 2)) rfl
      (by rw [pow_add]; omega) (by omega)
      (d * ((qsL m).length + 3) + (qsL m).length + 1)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hdepth) _) _)
    have hseed : Fintype.card (Seed L (6 * (L + 2))) ≤ 2 ^ L ^ 18 :=
      (seed_card_le L (6 * (L + 2))).trans
        (Nat.pow_le_pow_right (by norm_num) (seed_exp L hL))
    have hit := iter_bound m s ((L + 2) * (6 * (L + 2))) (qsL m).length (L * (m * m) + 5) L c1
      hL (Bb_le m s L (by omega)) (hc1 L hL)
      (d * ((qsL m).length + 3) + (qsL m).length + 1)
      (Fintype.card (Seed L (6 * (L + 2))), 1, Fintype.card (Seed L (6 * (L + 2)))) 18
      hseed (Nat.pow_pos (by omega)) hseed
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = L ^ (stepE c1)^[d * ((qsL m).length + 3) + (qsL m).length + 1] 18 :=
      ⟨_, rfl⟩
    rw [← hZ] at hit
    obtain ⟨a, b, c⟩ := hit
    have hZ1 : 1 ≤ Z := by rw [hZ]; exact Nat.pow_pos (by omega)
    have hfin : Z ≤ L ^ ((stepE c1)^[d * ((qsL m).length + 3) + (qsL m).length + 1] 18 + 2) := by
      rw [pow_add, ← hZ]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have hfin4 : 2 * Z + 2 ≤ L ^ ((stepE c1)^[d * ((qsL m).length + 3) + (qsL m).length + 1] 18 + 2) := by
      rw [pow_add, ← hZ]
      have h4 : 4 ≤ L ^ 2 := by nlinarith
      have : Z * 4 ≤ Z * L ^ 2 := Nat.mul_le_mul_left _ h4
      omega
    refine ⟨mons, pred, ?_, fun t ht => ((h2 t ht).trans b).trans hfin, h3⟩
    have hpZ : 0 < 2 ^ Z := Nat.pow_pos (by norm_num)
    calc mons.length
        ≤ (trF m s L (6 * (L + 2)) (d * ((qsL m).length + 3) + (qsL m).length + 1)).2.2
          * (2 * (trF m s L (6 * (L + 2)) (d * ((qsL m).length + 3) + (qsL m).length + 1)).1 + 1) := h1
      _ ≤ 2 ^ Z * (2 * 2 ^ Z + 1) := Nat.mul_le_mul c (by
          have : (trF m s L (6 * (L + 2)) (d * ((qsL m).length + 3) + (qsL m).length + 1)).1
            ≤ 2 ^ Z := a
          omega)
      _ ≤ 2 ^ Z * 2 ^ (Z + 2) := Nat.mul_le_mul_left _ (by rw [pow_add]; omega)
      _ = 2 ^ (2 * Z + 2) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hfin4

/-- The statement of `BTStatement.lean`, word for word. -/
theorem beigel_tarui_statement : ∀ (m d : ℕ), 1 ≤ m → ∃ e : ℕ, ∀ (n s : ℕ) (C : Circuit),
    (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} : Set GateOp) ∧
      g.inputs.length ≤ s ∧ ∀ u ∈ g.inputs, u < n + C.size) →
    C.output < n + C.size → C.size ≤ s → C.depth n ≤ d →
    ∃ (mons : List (Finset (Fin n))) (pred : ℕ → Bool),
      mons.length ≤ 2 ^ (Nat.clog 2 (s + n + 2) ^ e) ∧
      (∀ t ∈ mons, t.card ≤ Nat.clog 2 (s + n + 2) ^ e) ∧
      ∀ x : Fin n → Bool,
        pred ((mons.filter (fun t => decide (∀ i ∈ t, x i = true))).length)
          = C.eval (List.ofFn x) :=
  beigel_tarui

end final

end SP84


























#print axioms SP84.beigel_tarui_statement

-- End of beigel-tarui/BeigelTarui.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_5392a172
