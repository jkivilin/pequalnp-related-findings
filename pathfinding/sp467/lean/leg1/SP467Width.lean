import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push
import PEqualNP.Defs.ProofComplexity
import PEqualNP.Defs.ProofComplexityRestrict

/-
  pathfinding/sp467/lean/leg1/SP467Width.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_21d9ad75.
-/

/-!
# SP467 leg 1: width restriction for the hub's resolution (IPS Lemma 7.3 form)

Refutations of both restrictions `v := false` and `v := true` of width at most `k` combine
into a refutation of `F` of width at most `k + 1` (`width_combine`); contrapositively a
width lower bound `w` for `F` survives as `w - 1` for one of the two restrictions
(`width_restrict`). The hub's resolution has no weakening rule, so the combination re-inserts
the literal `(v, true)` only where the restriction removed it.
-/

namespace SP467Width

open PEqualNP.ProofComplexity

/-- The partial assignment that sets only `v`, to `b`. -/
def one {V : Type} [DecidableEq V] (v : V) (b : Bool) : V → Option Bool :=
  fun u => if u = v then some b else none

/-- The clause has no literal on `v`. -/
def NoVar {V : Type} (v : V) (C : Clause V) : Prop := ∀ l ∈ C, l.1 ≠ v

theorem restrict_one {V : Type} [DecidableEq V] {v : V} {b : Bool} {C C' : Clause V}
    (h : restrictClause (one v b) C = some C') :
    (v, b) ∉ C ∧ C' = C.filter (fun l => l.1 ≠ v) := by
  unfold restrictClause at h
  by_cases hc : ∃ l ∈ C, one v b l.1 = some l.2
  · simp only [hc, ↓reduceIte] at h
    exact absurd h (by simp)
  · simp only [hc, ↓reduceIte] at h
    refine ⟨fun hm => hc ⟨(v, b), hm, by simp [one]⟩, ?_⟩
    rw [← Option.some.inj h]
    apply Finset.filter_congr
    intro l _
    simp [one]

theorem restrict_noVar {V : Type} [DecidableEq V] {F : Set (Clause V)} {v : V} {b : Bool}
    {C' : Clause V} (h : C' ∈ restrictCNF F (one v b)) : NoVar v C' := by
  obtain ⟨C, -, hr⟩ := h
  obtain ⟨-, rfl⟩ := restrict_one hr
  intro l hl
  exact (Finset.mem_filter.1 hl).2

/-- A clause not containing `(v, b)` is its restriction or its restriction plus `(v, !b)`. -/
theorem shape {V : Type} [DecidableEq V] {v : V} {b : Bool} {C : Clause V} (hb : (v, b) ∉ C) :
    C = C.filter (fun l => l.1 ≠ v) ∨ C = insert (v, !b) (C.filter (fun l => l.1 ≠ v)) := by
  by_cases hm : (v, !b) ∈ C
  · right
    ext ⟨u, c⟩
    simp only [Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · intro hu
      by_cases huv : u = v
      · subst huv
        left
        refine ⟨rfl, ?_⟩
        cases c <;> cases b <;> simp_all
      · right
        exact ⟨hu, huv⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hu, -⟩)
      · exact hm
      · exact hu
  · left
    ext ⟨u, c⟩
    simp only [Finset.mem_filter]
    constructor
    · intro hu
      refine ⟨hu, ?_⟩
      rintro rfl
      cases c <;> cases b <;> simp_all
    · exact fun h => h.1

theorem deriv_noVar {V : Type} [DecidableEq V] {F : Set (Clause V)} {v : V}
    (hF : ∀ C ∈ F, NoVar v C) {π : List (Clause V)} (h : IsDerivation F π) :
    ∀ C ∈ π, NoVar v C := by
  induction h with
  | nil => simp
  | ax _ hC ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · exact hF _ hC
    · exact ih _ hD
  | res _ hC hD hR ih =>
    intro E hE
    rcases List.mem_cons.1 hE with rfl | hE
    · obtain ⟨u, -, -, rfl⟩ := hR
      intro l hl
      rcases Finset.mem_union.1 hl with hl | hl
      · exact ih _ hC l (Finset.mem_of_mem_erase hl)
      · exact ih _ hD l (Finset.mem_of_mem_erase hl)
    · exact ih _ hE

/-- `L` is `L'` with `(v, true)` possibly put back. -/
def Lift {V : Type} [DecidableEq V] (v : V) (L' L : Clause V) : Prop :=
  L = L' ∨ L = insert (v, true) L'

theorem lift_subset {V : Type} [DecidableEq V] {v : V} {L' L : Clause V} (h : Lift v L' L) :
    L' ⊆ L := by
  rcases h with rfl | rfl
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert _ _

theorem lift_card {V : Type} [DecidableEq V] {v : V} {L' L : Clause V} (h : Lift v L' L) :
    L.card ≤ L'.card + 1 := by
  rcases h with rfl | rfl
  · exact Nat.le_succ _
  · exact Finset.card_insert_le _ _

theorem lift_empty {V : Type} [DecidableEq V] {v : V} {L : Clause V} (h : Lift v ∅ L) :
    L = ∅ ∨ L = {(v, true)} := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp)

theorem lift_res {V : Type} [DecidableEq V] {v u : V} (huv : u ≠ v) {C' D' C D : Clause V}
    (hC : Lift v C' C) (hD : Lift v D' D) :
    Lift v (C'.erase (u, true) ∪ D'.erase (u, false))
      (C.erase (u, true) ∪ D.erase (u, false)) := by
  have h1 : ((v, true) : V × Bool) ≠ (u, true) := by
    intro h
    exact huv (Prod.ext_iff.1 h).1.symm
  have h2 : ((v, true) : V × Bool) ≠ (u, false) := by
    intro h
    exact Bool.noConfusion (Prod.ext_iff.1 h).2
  unfold Lift at *
  rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
  · exact Or.inl rfl
  · right
    rw [Finset.erase_insert_of_ne h2, Finset.union_insert]
  · right
    rw [Finset.erase_insert_of_ne h1, Finset.insert_union]
  · right
    rw [Finset.erase_insert_of_ne h1, Finset.erase_insert_of_ne h2, Finset.insert_union,
      Finset.union_insert, Finset.insert_idem]

/-- Step (1): replay a derivation from the restriction `v := false` with the original clauses
of `F`; every line keeps its shape up to putting `(v, true)` back. -/
theorem lift_deriv {V : Type} [DecidableEq V] (F : Set (Clause V)) (v : V) {p : List (Clause V)}
    (hp : IsDerivation (restrictCNF F (one v false)) p) :
    ∃ q, IsDerivation F q ∧ (∀ C' ∈ p, ∃ C ∈ q, Lift v C' C) ∧
      (∀ C ∈ q, ∃ C' ∈ p, Lift v C' C) := by
  induction hp with
  | nil => exact ⟨[], IsDerivation.nil, by simp, by simp⟩
  | ax _ hC ih =>
    obtain ⟨q, hq, hf, hb⟩ := ih
    obtain ⟨C0, hC0F, hr⟩ := hC
    obtain ⟨hnot, rfl⟩ := restrict_one hr
    have hl : Lift v (C0.filter (fun l => l.1 ≠ v)) C0 := shape hnot
    refine ⟨C0 :: q, IsDerivation.ax hq hC0F, ?_, ?_⟩
    · intro D' hD'
      rcases List.mem_cons.1 hD' with rfl | hD'
      · exact ⟨C0, List.mem_cons_self .., hl⟩
      · obtain ⟨D, hD, hDl⟩ := hf D' hD'
        exact ⟨D, List.mem_cons_of_mem _ hD, hDl⟩
    · intro D hD
      rcases List.mem_cons.1 hD with rfl | hD
      · exact ⟨_, List.mem_cons_self .., hl⟩
      · obtain ⟨D', hD', hDl⟩ := hb D hD
        exact ⟨D', List.mem_cons_of_mem _ hD', hDl⟩
  | res hπ hC' hD' hR ih =>
    obtain ⟨q, hq, hf, hb⟩ := ih
    obtain ⟨u, hu1, hu2, rfl⟩ := hR
    have huv : u ≠ v := deriv_noVar (fun _ h => restrict_noVar h) hπ _ hC' _ hu1
    obtain ⟨C, hC, hCl⟩ := hf _ hC'
    obtain ⟨D, hD, hDl⟩ := hf _ hD'
    have hl := lift_res huv hCl hDl
    refine ⟨(C.erase (u, true) ∪ D.erase (u, false)) :: q,
      IsDerivation.res hq hC hD ⟨u, lift_subset hCl hu1, lift_subset hDl hu2, rfl⟩, ?_, ?_⟩
    · intro E' hE'
      rcases List.mem_cons.1 hE' with rfl | hE'
      · exact ⟨_, List.mem_cons_self .., hl⟩
      · obtain ⟨E, hE, hEl⟩ := hf E' hE'
        exact ⟨E, List.mem_cons_of_mem _ hE, hEl⟩
    · intro E hE
      rcases List.mem_cons.1 hE with rfl | hE
      · exact ⟨_, List.mem_cons_self .., hl⟩
      · obtain ⟨E', hE', hEl⟩ := hb E hE
        exact ⟨E', List.mem_cons_of_mem _ hE', hEl⟩

/-- Steps (2) and (3): on top of a derivation `q` from `F` containing the unit clause
`{(v, true)}`, run a derivation from the restriction `v := true`, deriving each restricted
axiom `C.erase (v, false)` from `C` and the unit clause when it is not already in `F`. -/
theorem bridge_deriv {V : Type} [DecidableEq V] (F : Set (Clause V)) (v : V) (k : ℕ)
    (q : List (Clause V)) (hq : IsDerivation F q) (hunit : ({(v, true)} : Clause V) ∈ q)
    {p : List (Clause V)} (hp : IsDerivation (restrictCNF F (one v true)) p)
    (hw : ∀ C ∈ p, C.card ≤ k) :
    ∃ r, IsDerivation F (r ++ q) ∧ (∀ C ∈ p, C ∈ r ++ q) ∧ (∀ C ∈ r, C.card ≤ k + 1) := by
  induction hp with
  | nil => exact ⟨[], by simpa using hq, by simp, by simp⟩
  | @ax π C' hπ hC ih =>
    obtain ⟨r, hr, hm, hrw⟩ := ih (fun D hD => hw D (List.mem_cons_of_mem _ hD))
    have hC'w : C'.card ≤ k := hw C' (List.mem_cons_self ..)
    have hnv : NoVar v C' := restrict_noVar hC
    obtain ⟨C0, hC0F, hres⟩ := hC
    obtain ⟨hnot, hC'eq⟩ := restrict_one hres
    rcases shape hnot with h | h
    · rw [← hC'eq] at h
      subst h
      refine ⟨C0 :: r, IsDerivation.ax hr hC0F, ?_, ?_⟩
      · intro D hD
        rcases List.mem_cons.1 hD with rfl | hD
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hm D hD)
      · intro D hD
        rcases List.mem_cons.1 hD with rfl | hD
        · exact Nat.le_succ_of_le hC'w
        · exact hrw D hD
    · rw [← hC'eq] at h
      simp only [Bool.not_true] at h
      subst h
      have hnf : ((v, false) : V × Bool) ∉ C' := fun hm' => hnv _ hm' rfl
      have hres' : IsResolvent ({(v, true)} : Clause V) (insert (v, false) C') C' := by
        refine ⟨v, Finset.mem_singleton_self _, Finset.mem_insert_self _ _, ?_⟩
        rw [Finset.erase_singleton, Finset.empty_union, Finset.erase_insert hnf]
      refine ⟨C' :: insert (v, false) C' :: r, ?_, ?_, ?_⟩
      · refine IsDerivation.res (IsDerivation.ax hr hC0F) ?_ (List.mem_cons_self ..) hres'
        exact List.mem_cons_of_mem _ (List.mem_append_right _ hunit)
      · intro D hD
        rcases List.mem_cons.1 hD with rfl | hD
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hm D hD))
      · intro D hD
        rcases List.mem_cons.1 hD with rfl | hD
        · exact Nat.le_succ_of_le hC'w
        rcases List.mem_cons.1 hD with rfl | hD
        · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hC'w)
        · exact hrw D hD
  | @res π C' D' R' hπ hC hD hR ih =>
    obtain ⟨r, hr, hm, hrw⟩ := ih (fun E hE => hw E (List.mem_cons_of_mem _ hE))
    refine ⟨R' :: r, IsDerivation.res hr (hm _ hC) (hm _ hD) hR, ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.1 hE with rfl | hE
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hm E hE)
    · intro E hE
      rcases List.mem_cons.1 hE with rfl | hE
      · exact Nat.le_succ_of_le (hw _ (List.mem_cons_self ..))
      · exact hrw E hE

/-- Width combination: refutations of width at most `k` of both restrictions on `v` give a
refutation of `F` of width at most `k + 1`. -/
theorem width_combine (V : Type) [DecidableEq V] (F : Set (Clause V)) (v : V) (k : ℕ)
    (p0 p1 : List (Clause V))
    (h0 : IsRefutation (restrictCNF F (one v false)) p0)
    (h1 : IsRefutation (restrictCNF F (one v true)) p1)
    (w0 : ∀ C ∈ p0, C.card ≤ k) (w1 : ∀ C ∈ p1, C.card ≤ k) :
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp467/lean/leg1/SP467Width.lean · wm__gh_jkivilin_21d9ad75_1
    ∃ π, IsRefutation F π ∧ ∀ C ∈ π, C.card ≤ k + 1 := by
  obtain ⟨q, hq, hf, hb⟩ := lift_deriv F v h0.1
  have hqw : ∀ C ∈ q, C.card ≤ k + 1 := fun C hC => by
    obtain ⟨C', hC', hl⟩ := hb C hC
    exact (lift_card hl).trans (Nat.succ_le_succ (w0 C' hC'))
  obtain ⟨E, hE, hl⟩ := hf ∅ h0.2
  rcases lift_empty hl with rfl | rfl
  · exact ⟨q, ⟨hq, hE⟩, hqw⟩
  · obtain ⟨r, hr, hm, hrw⟩ := bridge_deriv F v k q hq hE h1.1 w1
    refine ⟨r ++ q, ⟨hr, hm ∅ h1.2⟩, ?_⟩
    intro C hC
    rcases List.mem_append.1 hC with hC | hC
    · exact hrw C hC
    · exact hqw C hC

/-- Width restriction (Itsykson–Podolskii–Shekhovtsov, Lemma 7.3 form): if every resolution
refutation of `F` has a clause with at least `w` literals, then for some value `b` of `v`
every refutation of the restriction `v := b` has a clause with at least `w - 1` literals. -/
theorem width_restrict (V : Type) [DecidableEq V] (F : Set (Clause V)) (v : V) (w : ℕ)
    (h : ∀ π, IsRefutation F π → ∃ C ∈ π, w ≤ C.card) :
    ∃ b : Bool, ∀ π, IsRefutation (restrictCNF F (one v b)) π → ∃ C ∈ π, w - 1 ≤ C.card := by
  by_contra hne
  push Not at hne
  obtain ⟨p0, h0, hw0⟩ := hne false
  obtain ⟨p1, h1, hw1⟩ := hne true
  have hpos : 0 < w - 1 := by simpa using hw0 ∅ h0.2
  obtain ⟨π, hπ, hwπ⟩ := width_combine V F v (w - 2) p0 p1 h0 h1
    (fun C hC => by have := hw0 C hC; omega) (fun C hC => by have := hw1 C hC; omega)
  obtain ⟨C, hC, hwC⟩ := h π hπ
  have := hwπ C hC
  omega

/-! ## Control: `F = {{x₀}, {¬x₀}}` on `Fin 1` -/

def F1 : Set (Clause (Fin 1)) := {{(0, true)}, {(0, false)}}

private theorem wm__gh_jkivilin_21d9ad75_1 : True := trivial

theorem nonempty_line {V : Type} [DecidableEq V] {F : Set (Clause V)}
    (hF : ∀ C ∈ F, C.Nonempty) {π : List (Clause V)} (h : IsDerivation F π) (hne : π ≠ []) :
    ∃ C ∈ π, 1 ≤ C.card := by
  cases h with
  | nil => exact absurd rfl hne
  | ax _ hC => exact ⟨_, List.mem_cons_self .., Finset.card_pos.2 (hF _ hC)⟩
  | res _ hC _ hR =>
    obtain ⟨u, hu, -, -⟩ := hR
    exact ⟨_, List.mem_cons_of_mem _ hC, Finset.card_pos.2 ⟨_, hu⟩⟩

theorem control_refutation : IsRefutation F1 [∅, {(0, false)}, {(0, true)}] := by
  refine ⟨?_, List.mem_cons_self ..⟩
  refine IsDerivation.res (C := {(0, true)}) (D := {(0, false)})
    (IsDerivation.ax (IsDerivation.ax IsDerivation.nil (by simp [F1])) (by simp [F1]))
    (by simp) (by simp) ⟨0, by simp, by simp, by decide⟩

theorem control_wide : ∀ π, IsRefutation F1 π → ∃ C ∈ π, 1 ≤ C.card := by
  intro π hπ
  refine nonempty_line ?_ hπ.1 (List.ne_nil_of_mem hπ.2)
  intro C hC
  rcases hC with rfl | rfl <;> simp

theorem control_restrict (b : Bool) : (∅ : Clause (Fin 1)) ∈ restrictCNF F1 (one 0 b) := by
  cases b
  · exact ⟨{(0, true)}, by simp [F1], by decide⟩
  · exact ⟨{(0, false)}, by simp [F1], by decide⟩

theorem control_combine : ∃ π, IsRefutation F1 π ∧ ∀ C ∈ π, C.card ≤ 1 :=
  width_combine (Fin 1) F1 0 0 [∅] [∅]
    ⟨IsDerivation.ax IsDerivation.nil (control_restrict false), List.mem_cons_self ..⟩
    ⟨IsDerivation.ax IsDerivation.nil (control_restrict true), List.mem_cons_self ..⟩
    (by simp) (by simp)

theorem control_width_restrict :
    ∃ b : Bool, ∀ π, IsRefutation (restrictCNF F1 (one 0 b)) π → ∃ C ∈ π, 1 - 1 ≤ C.card :=
  width_restrict (Fin 1) F1 0 1 control_wide

end SP467Width

#print axioms SP467Width.width_combine
#print axioms SP467Width.width_restrict
#print axioms SP467Width.control_refutation
#print axioms SP467Width.control_wide
#print axioms SP467Width.control_restrict
#print axioms SP467Width.control_combine
#print axioms SP467Width.control_width_restrict

-- End of pathfinding/sp467/lean/leg1/SP467Width.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_21d9ad75
