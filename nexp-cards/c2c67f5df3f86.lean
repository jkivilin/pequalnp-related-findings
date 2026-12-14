import Mathlib

/-
  nexp-cards/c2c67f5df3f86.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_40306699.
-/

/-! Card 2c67f5df3f86 (derived from the bound of ca1d1f14737a), in a formalisation of the model of the parent 90f4fe32bd3f.
Columns are `0, …, m-1`; `A j` is the support of column `j`. A set `G` of columns sharing one answer is feasible
at error `e` when `m - a ≤ e + |⋂_{j ∈ G} A j|` for every `a ∈ G`. -/
namespace SP268I

/-- The common part of the supports of the columns in `G` (inside `{0, …, m-1}`). -/
def inter (m : ℕ) (A : ℕ → Finset ℕ) (G : Finset ℕ) : Finset ℕ :=
  (Finset.range m).filter fun x => ∀ j ∈ G, x ∈ A j

/-- `G` can share one answer at error `e`. -/
def Feas (m e : ℕ) (A : ℕ → Finset ℕ) (G : Finset ℕ) : Prop :=
  ∀ a ∈ G, m ≤ a + e + (inter m A G).card

theorem feas_subset {m e : ℕ} {A : ℕ → Finset ℕ} {G G' : Finset ℕ} (h : Feas m e A G) (hs : G' ⊆ G) :
    Feas m e A G' := by
  intro a ha
  have h1 := h a (hs ha)
  have h2 : (inter m A G).card ≤ (inter m A G').card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx1, fun j hj => hx2 j (hs hj)⟩
  omega

theorem feas_mono {m e e' : ℕ} {A : ℕ → Finset ℕ} {G : Finset ℕ} (h : Feas m e A G) (he : e ≤ e') :
    Feas m e' A G := by
  intro a ha
  have := h a ha
  omega


/-- `[lo, hi)` is cut into `n` consecutive (possibly empty) intervals, each feasible at error `e`. -/
def IC (m e : ℕ) (A : ℕ → Finset ℕ) (lo hi n : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, c 0 = lo ∧ c n = hi ∧ (∀ i < n, c i ≤ c (i + 1)) ∧
    ∀ i < n, Feas m e A (Finset.Ico (c i) (c (i + 1)))

theorem feas_empty (m e : ℕ) (A : ℕ → Finset ℕ) (x : ℕ) : Feas m e A (Finset.Ico x x) := by
  intro a ha; simp at ha

theorem ic_zero (m e : ℕ) (A : ℕ → Finset ℕ) (lo : ℕ) : IC m e A lo lo 0 :=
  ⟨fun _ => lo, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩

theorem ic_one {m e : ℕ} {A : ℕ → Finset ℕ} {lo hi : ℕ} (hle : lo ≤ hi) (h : Feas m e A (Finset.Ico lo hi)) :
    IC m e A lo hi 1 := by
  refine ⟨fun i => if i = 0 then lo else hi, by simp, by simp, ?_, ?_⟩
  · intro i hi
    have : i = 0 := by omega
    subst this; simpa using hle
  · intro i hi
    have : i = 0 := by omega
    subst this; simpa using h

theorem ic_concat {m e : ℕ} {A : ℕ → Finset ℕ} {lo mid hi n1 n2 : ℕ} (h1 : IC m e A lo mid n1)
    (h2 : IC m e A mid hi n2) : IC m e A lo hi (n1 + n2) := by
  obtain ⟨c1, a1, b1, m1, f1⟩ := h1
  obtain ⟨c2, a2, b2, m2, f2⟩ := h2
  have key : ∀ i, i < n1 + n2 →
      (if i ≤ n1 then c1 i else c2 (i - n1)) ≤ (if i + 1 ≤ n1 then c1 (i + 1) else c2 (i + 1 - n1)) ∧
      Feas m e A (Finset.Ico (if i ≤ n1 then c1 i else c2 (i - n1))
        (if i + 1 ≤ n1 then c1 (i + 1) else c2 (i + 1 - n1))) := by
    intro i hi
    by_cases hc : i + 1 ≤ n1
    · have hc' : i ≤ n1 := by omega
      rw [if_pos hc, if_pos hc']
      exact ⟨m1 i (by omega), f1 i (by omega)⟩
    · by_cases hc' : i ≤ n1
      · have hi1 : i = n1 := by omega
        subst hi1
        rw [if_neg hc, if_pos hc', b1, ← a2]
        have e : i + 1 - i = 0 + 1 := by omega
        rw [e]
        exact ⟨m2 0 (by omega), f2 0 (by omega)⟩
      · rw [if_neg hc, if_neg hc']
        have e : i + 1 - n1 = (i - n1) + 1 := by omega
        rw [e]
        exact ⟨m2 (i - n1) (by omega), f2 (i - n1) (by omega)⟩
  refine ⟨fun i => if i ≤ n1 then c1 i else c2 (i - n1), ?_, ?_, fun i hi => (key i hi).1,
    fun i hi => (key i hi).2⟩
  · simp [a1]
  · by_cases hn : n2 = 0
    · subst hn
      simp only [add_zero, le_refl, if_true]
      rw [b1, ← a2]; exact b2
    · have : ¬ n1 + n2 ≤ n1 := by omega
      simp only [this, if_false]
      have e : n1 + n2 - n1 = n2 := by omega
      rw [e]; exact b2

theorem ic_mono {m e : ℕ} {A : ℕ → Finset ℕ} {lo hi n n' : ℕ} (h : IC m e A lo hi n) (hn : n ≤ n') :
    IC m e A lo hi n' := by
  obtain ⟨k, rfl⟩ : ∃ k, n' = n + k := ⟨n' - n, by omega⟩
  clear hn
  induction k with
  | zero => exact h
  | succ k ih =>
    have := ic_concat ih (ic_one (le_refl hi) (feas_empty m e A hi))
    rwa [add_assoc] at this

/-- `t` singletons followed by one interval. -/
theorem ic_peel {m e : ℕ} {A : ℕ → Finset ℕ} (b : ℕ) :
    ∀ t a, a ≤ b + 1 → (∀ j, a ≤ j → j ≤ b → Feas m e A (Finset.Ico j (j + 1))) →
      Feas m e A (Finset.Ico (a + t) (b + 1)) → IC m e A a (b + 1) (t + 1) := by
  intro t
  induction t with
  | zero =>
    intro a ha _ hf
    exact ic_one ha (by simpa using hf)
  | succ t ih =>
    intro a ha hs hf
    by_cases hab : a = b + 1
    · subst hab
      exact ic_mono (ic_zero m e A (b + 1)) (by omega)
    · have h1 : IC m e A a (a + 1) 1 := ic_one (by omega) (hs a (le_refl a) (by omega))
      have h2 : IC m e A (a + 1) (b + 1) (t + 1) :=
        ih (a + 1) (by omega) (fun j hj hjb => hs j (by omega) hjb)
          (by have e : a + 1 + t = a + (t + 1) := by omega
              rw [e]; exact hf)
      have := ic_concat h1 h2
      have e : 1 + (t + 1) = t + 1 + 1 := by omega
      rwa [e] at this

/-- An interval whose two endpoints lie in one group feasible at `e`: after `d - s` columns the rest is feasible
at error `e + s`, where `d` bounds the gap. -/
theorem tail_feas {m e d s : ℕ} {A : ℕ → Finset ℕ}
    (hgap : ∀ a b, a ≤ b → b < m → (inter m A {a, b}).card ≤ (inter m A (Finset.Icc a b)).card + d)
    (hsd : s ≤ d) {G : Finset ℕ} (hG : Feas m e A G) {a b : ℕ} (ha : a ∈ G) (hb : b ∈ G) (hab : a ≤ b)
    (hbm : b < m) : Feas m (e + s) A (Finset.Ico (a + (d - s)) (b + 1)) := by
  intro x hx
  have hx1 := (Finset.mem_Ico.mp hx).1
  have h1 := hG a ha
  have h2 := hgap a b hab hbm
  have h3 : (inter m A G).card ≤ (inter m A {a, b}).card := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hy1, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · rw [h]; exact hy2 a ha
    · rw [Finset.mem_singleton.mp h]; exact hy2 b hb
  have h4 : (inter m A (Finset.Icc a b)).card ≤ (inter m A (Finset.Ico (a + (d - s)) (b + 1))).card := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hy1, ?_⟩
    intro j hj
    have := Finset.mem_Ico.mp hj
    exact hy2 j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  omega

/-- The pairing induction. -/
theorem pairing {m e d s : ℕ} {A : ℕ → Finset ℕ} (lab : ℕ → ℕ)
    (hcls : ∀ k, Feas m e A ((Finset.range m).filter fun j => lab j = k))
    (hgap : ∀ a b, a ≤ b → b < m → (inter m A {a, b}).card ≤ (inter m A (Finset.Icc a b)).card + d)
    (hsd : s ≤ d) :
    ∀ K c0, c0 ≤ m → ∀ L : Finset ℕ, L.card ≤ K → (∀ j, c0 ≤ j → j < m → lab j ∈ L) →
      IC m (e + s) A c0 m (K + (d - s) * (K / 2)) := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro c0 hc0 L hL hlab
    have hmem : ∀ j, j < m → j ∈ (Finset.range m).filter fun i => lab i = lab j := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, rfl⟩
    have hsingle : ∀ j, j < m → Feas m (e + s) A (Finset.Ico j (j + 1)) := by
      intro j hj
      apply feas_mono (feas_subset (hcls (lab j)) ?_) (by omega)
      intro i hi
      have : i = j := by have := Finset.mem_Ico.mp hi; omega
      rw [this]; exact hmem j hj
    by_cases hcm : c0 = m
    · rw [hcm]
      exact ic_mono (ic_zero m (e + s) A m) (by omega)
    · have hc0m : c0 < m := by omega
      have hXL : lab c0 ∈ L := hlab c0 (le_refl c0) hc0m
      have hK1 : 1 ≤ K := le_trans (Finset.card_pos.mpr ⟨_, hXL⟩) hL
      by_cases hall : ∀ j, c0 ≤ j → j < m → lab j = lab c0
      · have hf : Feas m (e + s) A (Finset.Ico c0 m) := by
          apply feas_mono (feas_subset (hcls (lab c0)) ?_) (by omega)
          intro j hj
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hall j h1 h2⟩
        exact ic_mono (ic_one hc0 hf) (by omega)
      · have hex : ∃ j, c0 ≤ j ∧ j < m ∧ lab j ≠ lab c0 := by
          by_contra hno
          apply hall
          intro j h1 h2
          by_contra h3
          exact hno ⟨j, h1, h2, h3⟩
        classical
        obtain ⟨a2, ⟨ha2c, ha2m, ha2ne⟩, ha2min⟩ : ∃ a2, (c0 ≤ a2 ∧ a2 < m ∧ lab a2 ≠ lab c0) ∧
            ∀ j < a2, ¬ (c0 ≤ j ∧ j < m ∧ lab j ≠ lab c0) :=
          ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
        have hYL : lab a2 ∈ L := hlab a2 ha2c ha2m
        have hK2 : 2 ≤ K := by
          have hsub : ({lab c0, lab a2} : Finset ℕ) ⊆ L := by
            intro k hk
            rcases Finset.mem_insert.mp hk with h | h
            · rw [h]; exact hXL
            · rw [Finset.mem_singleton.mp h]; exact hYL
          have := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm ha2ne)] at this
          omega
        -- the last column with one of the two labels
        have hne : ((Finset.range m).filter fun j => lab j = lab c0 ∨ lab j = lab a2).Nonempty :=
          ⟨a2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha2m, Or.inr rfl⟩⟩
        obtain ⟨B, hBmem, hBmax⟩ : ∃ B, B ∈ (Finset.range m).filter (fun j => lab j = lab c0 ∨ lab j = lab a2) ∧
            ∀ j ∈ (Finset.range m).filter (fun j => lab j = lab c0 ∨ lab j = lab a2), j ≤ B :=
          ⟨_, Finset.max'_mem _ hne, fun j hj => Finset.le_max' _ j hj⟩
        obtain ⟨hBr, hBlab⟩ := Finset.mem_filter.mp hBmem
        have hBm : B < m := Finset.mem_range.mp hBr
        have hc0B : c0 ≤ B := hBmax c0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc0m, Or.inl rfl⟩)
        have ha2B : a2 ≤ B := hBmax a2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha2m, Or.inr rfl⟩)
        have hfirst : IC m (e + s) A c0 (B + 1) (2 + (d - s)) := by
          rcases hBlab with hBX | hBY
          · have ht := tail_feas hgap hsd (hcls (lab c0)) (hmem c0 hc0m)
              (Finset.mem_filter.mpr ⟨hBr, hBX⟩) hc0B hBm
            have := ic_peel (m := m) (e := e + s) (A := A) B (d - s) c0 (by omega)
              (fun j _ hjb => hsingle j (by omega)) ht
            exact ic_mono this (by omega)
          · have hpre : IC m (e + s) A c0 a2 1 := by
              apply ic_one ha2c
              apply feas_mono (feas_subset (hcls (lab c0)) ?_) (by omega)
              intro j hj
              obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
              by_contra h3
              exact ha2min j h2 ⟨h1, by omega, h3⟩
            have ht := tail_feas hgap hsd (hcls (lab a2)) (hmem a2 ha2m)
              (Finset.mem_filter.mpr ⟨hBr, hBY⟩) ha2B hBm
            have hmid := ic_peel (m := m) (e := e + s) (A := A) B (d - s) a2 (by omega)
              (fun j _ hjb => hsingle j (by omega)) ht
            have := ic_concat hpre hmid
            exact ic_mono this (by omega)
        -- the rest uses neither label
        have hrest : IC m (e + s) A (B + 1) m ((K - 2) + (d - s) * ((K - 2) / 2)) := by
          apply ih (K - 2) (by omega) (B + 1) (by omega) ((L.erase (lab c0)).erase (lab a2))
          · have h1 : (L.erase (lab c0)).card = L.card - 1 := Finset.card_erase_of_mem hXL
            have h2 : ((L.erase (lab c0)).erase (lab a2)).card = (L.erase (lab c0)).card - 1 :=
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha2ne, hYL⟩)
            omega
          · intro j hj hjm
            have hjL := hlab j (by omega) hjm
            have hnX : lab j ≠ lab c0 := by
              intro h
              have := hBmax j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, Or.inl h⟩)
              omega
            have hnY : lab j ≠ lab a2 := by
              intro h
-- github.com/jkivilin/pequalnp-related-findings · nexp-cards/c2c67f5df3f86.lean · wm__gh_jkivilin_40306699_1
              have := hBmax j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, Or.inr h⟩)
              omega
            exact Finset.mem_erase.mpr ⟨hnY, Finset.mem_erase.mpr ⟨hnX, hjL⟩⟩
        have hcat := ic_concat hfirst hrest
        obtain ⟨k', rfl⟩ : ∃ k', K = k' + 2 := ⟨K - 2, by omega⟩
        have e1 : k' + 2 - 2 = k' := by omega
        have e2 : (k' + 2) / 2 = k' / 2 + 1 := Nat.add_div_right k' (by norm_num)
        rw [e1] at hcat
        rw [e2]
        have e3 : 2 + (d - s) + (k' + (d - s) * (k' / 2)) = k' + 2 + (d - s) * (k' / 2 + 1) := by ring
        rw [← e3]; exact hcat

end SP268I

open SP268I in
/-- Card 2c67f5df3f86: if `K` answers suffice at error `e` (a labelling with labels below `K` whose classes are
feasible) and `d` bounds the gap, then `K` consecutive groups suffice at error `e + d`, and `(d + 1) * K`
consecutive groups suffice at error `e`. -/
theorem X (m e d K : ℕ) (A : ℕ → Finset ℕ) (lab : ℕ → ℕ) (hlab : ∀ j < m, lab j < K)
    (hcls : ∀ k, Feas m e A ((Finset.range m).filter fun j => lab j = k))
    (hgap : ∀ a b, a ≤ b → b < m → (inter m A {a, b}).card ≤ (inter m A (Finset.Icc a b)).card + d) :
    (∃ c : ℕ → ℕ, c 0 = 0 ∧ c K = m ∧ (∀ i < K, c i ≤ c (i + 1)) ∧
      ∀ i < K, Feas m (e + d) A (Finset.Ico (c i) (c (i + 1)))) ∧
    (∃ c : ℕ → ℕ, c 0 = 0 ∧ c ((d + 1) * K) = m ∧ (∀ i < (d + 1) * K, c i ≤ c (i + 1)) ∧
      ∀ i < (d + 1) * K, Feas m e A (Finset.Ico (c i) (c (i + 1)))) := by
  constructor
  · have h := pairing (s := d) lab hcls hgap (le_refl d) K 0 (Nat.zero_le m) (Finset.range K) (by simp)
      (fun j _ hj => Finset.mem_range.mpr (hlab j hj))
    have h' : IC m (e + d) A 0 m K := by simpa using h
    exact h'
  · have h := pairing (s := 0) lab hcls hgap (Nat.zero_le d) K 0 (Nat.zero_le m) (Finset.range K) (by simp)
      (fun j _ hj => Finset.mem_range.mpr (hlab j hj))
    have h' : IC m e A 0 m (K + d * (K / 2)) := by simpa using h
    have hle : K + d * (K / 2) ≤ (d + 1) * K := by
      have : d * (K / 2) ≤ d * K := Nat.mul_le_mul_left d (Nat.div_le_self K 2)
      nlinarith
    exact ic_mono h' hle

#print axioms X

-- End of nexp-cards/c2c67f5df3f86.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_40306699
