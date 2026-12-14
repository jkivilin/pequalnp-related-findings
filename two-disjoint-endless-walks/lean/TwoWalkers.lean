import Mathlib

/-
  two-disjoint-endless-walks/lean/TwoWalkers.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_36545d7c.
-/

namespace PEqualNP.Outside.L_lib_26158

namespace TwoWalkers

variable {V : Type*} [DecidableEq V]

structure Gr (S : Finset V) (N : V → Finset V) : Prop where
  sub : ∀ v ∈ S, N v ⊆ S
  loop : ∀ v ∈ S, v ∉ N v
  deg : ∀ v ∈ S, 3 ≤ (N v).card

def Split (S : Finset V) (N : V → Finset V) (s t : V) : Prop :=
  ∃ A B : Set V, s ∈ A ∧ t ∈ B ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
    (∀ v ∈ A, ∃ w ∈ N v, w ∈ A) ∧ (∀ v ∈ B, ∃ w ∈ N v, w ∈ B)

omit [DecidableEq V] in
theorem Split.symm {S : Finset V} {N : V → Finset V} {s t : V} (h : Split S N s t) : Split S N t s := by
  obtain ⟨A, B, hs, ht, hA, hB, hd, cA, cB⟩ := h
  exact ⟨B, A, ht, hs, hB, hA, hd.symm, cB, cA⟩

omit [DecidableEq V] in

theorem split_of_homes {S : Finset V} {N : V → Finset V} {h k x y : V} {D B : Set V}
    (hhS : h ∈ S) (hkS : k ∈ S) (hhk : h ≠ k) (hx : x ∈ D) (hy : y ∈ B) (hhx : x ∈ N h) (hky : y ∈ N k)
    (hDS : D ⊆ S) (hBS : B ⊆ S) (hd : Disjoint D B)
    (hkD : k ∉ D) (hhB : h ∉ B)
    (cD : ∀ v ∈ D, (∃ w ∈ N v, w ∈ D) ∨ h ∈ N v) (cB : ∀ v ∈ B, (∃ w ∈ N v, w ∈ B) ∨ k ∈ N v) :
    Split S N h k := by
  refine ⟨insert h D, insert k B, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.insert_subset hhS hDS
  · exact Set.insert_subset hkS hBS
  · rw [Set.disjoint_left] at hd ⊢
    rintro v (rfl | hv) (rfl | hw)
    · exact hhk rfl
    · exact hhB hw
    · exact hkD hv
    · exact hd hv hw
  · rintro v (rfl | hv)
    · exact ⟨x, hhx, Or.inr hx⟩
    · rcases cD v hv with ⟨w, hw, hwD⟩ | hw
      · exact ⟨w, hw, Or.inr hwD⟩
      · exact ⟨h, hw, Or.inl rfl⟩
  · rintro v (rfl | hv)
    · exact ⟨y, hky, Or.inr hy⟩
    · rcases cB v hv with ⟨w, hw, hwB⟩ | hw
      · exact ⟨w, hw, Or.inr hwB⟩
      · exact ⟨k, hw, Or.inl rfl⟩

omit [DecidableEq V] in

theorem lift {S : Finset V} {N : V → Finset V} {s t x y : V} {A B : Set V}
    (hsS : s ∈ S) (htS : t ∈ S) (hst : s ≠ t)
    (hsx : x ∈ N s) (hsy : y ∈ N s) (htx : x ∈ N t) (hty : y ∈ N t) (hxs : x ≠ s)
    (hx : x ∈ A) (hy : y ∈ B) (hAS : A ⊆ S) (hBS : B ⊆ S) (hd : Disjoint A B)
    (htA : t ∉ A) (htB : t ∉ B) (hsB : s ∉ B)
    (cA : ∀ v ∈ A, v ≠ s → (∃ w ∈ N v, w ∈ A ∧ w ≠ s) ∨ s ∈ N v ∨ t ∈ N v)
    (cB : ∀ v ∈ B, (∃ w ∈ N v, w ∈ B) ∨ (s ∈ N v ∧ t ∈ N v)) : Split S N s t := by
  let r : V → V → Prop := fun v w => w ∈ N v ∧ w ∈ A ∧ w ≠ s
  have hX : ∀ v, Relation.ReflTransGen r x v → v ∈ A ∧ v ≠ s := by
    intro v hv
    induction hv with
    | refl => exact ⟨hx, hxs⟩
    | tail _ h _ => exact h.2
  by_cases hend : ∃ z, Relation.ReflTransGen r x z ∧ (s ∈ N z ∨ t ∈ N z)
  · obtain ⟨z, hz, hzh⟩ := hend
    let D : Set V := {v | Relation.ReflTransGen r x v ∧ Relation.ReflTransGen r v z}
    have hDA : D ⊆ A := fun v hv => (hX v hv.1).1
    have hsD : s ∉ D := fun h => (hX s h.1).2 rfl
    have htD : t ∉ D := fun h => htA (hDA h)
    have hxD : x ∈ D := ⟨Relation.ReflTransGen.refl, hz⟩
    have step : ∀ v ∈ D, (∃ w ∈ N v, w ∈ D) ∨ v = z := by
      rintro v ⟨h1, h2⟩
      rcases Relation.ReflTransGen.cases_head h2 with h | ⟨w, hw, hwz⟩
      · exact Or.inr h
      · exact Or.inl ⟨w, hw.1, h1.tail hw, hwz⟩
    have dD : Disjoint D B := hd.mono_left hDA
    rcases hzh with hzs | hzt
    · refine split_of_homes hsS htS hst hxD hy hsx hty (hDA.trans hAS) hBS dD htD hsB ?_ ?_
      · intro v hv
        rcases step v hv with h | rfl
        · exact Or.inl h
        · exact Or.inr hzs
      · exact fun v hv => (cB v hv).imp id And.right
    · refine Split.symm (split_of_homes htS hsS hst.symm hxD hy htx hsy (hDA.trans hAS) hBS dD hsD htB ?_ ?_)
      · intro v hv
        rcases step v hv with h | rfl
        · exact Or.inl h
        · exact Or.inr hzt
      · exact fun v hv => (cB v hv).imp id And.left
  · push Not at hend
    let D : Set V := {v | Relation.ReflTransGen r x v}
    have hDA : D ⊆ A := fun v hv => (hX v hv).1
    refine split_of_homes (D := D) hsS htS hst Relation.ReflTransGen.refl hy hsx hty (hDA.trans hAS) hBS
      (hd.mono_left hDA) (fun h => htA (hDA h)) hsB ?_ (fun v hv => (cB v hv).imp id And.right)
    intro v hv
    obtain ⟨hvA, hvs⟩ := hX v hv
    rcases cA v hvA hvs with ⟨w, hw, hwA, hws⟩ | h | h
    · exact Or.inl ⟨w, hw, Relation.ReflTransGen.tail hv ⟨hw, hwA, hws⟩⟩
    · exact absurd h (hend v hv).1
    · exact absurd h (hend v hv).2

theorem both_shared (S : Finset V) (N : V → Finset V) (hG : Gr S N)
    (IH : ∀ (S' : Finset V) (N' : V → Finset V), S'.card < S.card → Gr S' N' →
      ∀ u ∈ S', ∀ v ∈ S', u ≠ v → Split S' N' u v)
    (s t a b : V) (hsS : s ∈ S) (htS : t ∈ S) (hst : s ≠ t) (hab : a ≠ b)
    (hNs : N s = {t, a, b}) (hNt : N t = {s, a, b}) : Split S N s t := by
  have hsl := hG.loop s hsS
  have htl := hG.loop t htS
  rw [hNs] at hsl
  rw [hNt] at htl
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hsl htl
  obtain ⟨-, hsa, hsb⟩ := hsl
  obtain ⟨-, hta, htb⟩ := htl
  have sa : a ∈ N s := by simp [hNs]
  have sb : b ∈ N s := by simp [hNs]
  have ta : a ∈ N t := by simp [hNt]
  have tb : b ∈ N t := by simp [hNt]
  have haS : a ∈ S := hG.sub s hsS sa
  have hbS : b ∈ S := hG.sub s hsS sb
  by_cases hcard : S.card ≤ 4
  · have full : ∀ v ∈ S, N v = S.erase v := by
      intro v hv
      apply Finset.eq_of_subset_of_card_le
      · exact fun w hw => Finset.mem_erase.2 ⟨fun e => hG.loop v hv (e ▸ hw), hG.sub v hv hw⟩
      · have := hG.deg v hv
        rw [Finset.card_erase_of_mem hv]; omega
    have as : s ∈ N a := by rw [full a haS]; exact Finset.mem_erase.2 ⟨hsa, hsS⟩
    have bt : t ∈ N b := by rw [full b hbS]; exact Finset.mem_erase.2 ⟨htb, htS⟩
    refine split_of_homes (D := {a}) (B := {b}) hsS htS hst rfl rfl sa tb ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa using haS
    · simpa using hbS
    · simpa using hab
    · simpa using hta
    · simpa using hsb
    · rintro v rfl; exact Or.inr as
    · rintro v rfl; exact Or.inr bt
  push Not at hcard
  let N' : V → Finset V := fun v =>
    if v = s then (S.erase s).erase t
    else if s ∈ N v ∧ t ∈ N v then (S.erase v).erase t
    else if t ∈ N v then insert s ((N v).erase t) else N v
  have hG' : Gr (S.erase t) N' := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv w hw
      obtain ⟨hvt, hvS⟩ := Finset.mem_erase.1 hv
      have hsub := hG.sub v hvS
      simp only [N'] at hw
      split_ifs at hw with h1 h2 h3
      · simp only [Finset.mem_erase] at hw ⊢; tauto
      · simp only [Finset.mem_erase] at hw ⊢; tauto
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact Finset.mem_erase.2 ⟨hst, hsS⟩
        · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hw).1, hsub (Finset.mem_erase.1 hw).2⟩
      · exact Finset.mem_erase.2 ⟨fun e => h3 (e ▸ hw), hsub hw⟩
    · intro v hv hw
      obtain ⟨hvt, hvS⟩ := Finset.mem_erase.1 hv
      have hl := hG.loop v hvS
      simp only [N'] at hw
      split_ifs at hw with h1 h2 h3
      · simp [h1] at hw
      · simp at hw
      · rcases Finset.mem_insert.1 hw with h | hw
        · exact h1 h
        · exact hl (Finset.mem_erase.1 hw).2
      · exact hl hw
    · intro v hv
      obtain ⟨hvt, hvS⟩ := Finset.mem_erase.1 hv
      have hdeg := hG.deg v hvS
      have hc : 3 ≤ ((S.erase v).erase t).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun e => hvt e.symm, htS⟩), Finset.card_erase_of_mem hvS]
        omega
      simp only [N']
      split_ifs with h1 h2 h3
      · rw [← h1]; exact hc
      · exact hc
      · have hs' : s ∉ (N v).erase t := fun h => h2 ⟨(Finset.mem_erase.1 h).2, h3⟩
        rw [Finset.card_insert_of_notMem hs', Finset.card_erase_of_mem h3]; omega
      · exact hdeg
  obtain ⟨A, B, haA, hbB, hAS, hBS, hd, cA, cB⟩ := IH (S.erase t) N' (Finset.card_erase_lt_of_mem htS) hG'
    a (Finset.mem_erase.2 ⟨fun e => hta e.symm, haS⟩) b (Finset.mem_erase.2 ⟨fun e => htb e.symm, hbS⟩) hab
  have sub' : ∀ C : Set V, C ⊆ (S.erase t : Finset V) → C ⊆ S ∧ t ∉ C := fun C hC =>
    ⟨fun v hv => (Finset.mem_erase.1 (hC hv)).2, fun h => (Finset.mem_erase.1 (hC h)).1 rfl⟩
  have fA : ∀ C : Set V, (∀ v ∈ C, ∃ w ∈ N' v, w ∈ C) →
      ∀ v ∈ C, v ≠ s → (∃ w ∈ N v, w ∈ C ∧ w ≠ s) ∨ s ∈ N v ∨ t ∈ N v := by
    intro C cC v hv hvs
    by_cases h1 : s ∈ N v
    · exact Or.inr (Or.inl h1)
    by_cases h2 : t ∈ N v
    · exact Or.inr (Or.inr h2)
    obtain ⟨w, hw, hwC⟩ := cC v hv
    simp only [N', hvs, h1, h2, ite_false, false_and] at hw
    exact Or.inl ⟨w, hw, hwC, fun e => h1 (e ▸ hw)⟩
  have fB : ∀ C : Set V, s ∉ C → (∀ v ∈ C, ∃ w ∈ N' v, w ∈ C) →
      ∀ v ∈ C, (∃ w ∈ N v, w ∈ C) ∨ (s ∈ N v ∧ t ∈ N v) := by
    intro C hsC cC v hv
    by_cases h2 : s ∈ N v ∧ t ∈ N v
    · exact Or.inr h2
    have hvs : v ≠ s := fun e => hsC (e ▸ hv)
    obtain ⟨w, hw, hwC⟩ := cC v hv
    simp only [N', hvs, h2, ite_false] at hw
    split_ifs at hw with h3
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact absurd hwC hsC
      · exact Or.inl ⟨w, (Finset.mem_erase.1 hw).2, hwC⟩
    · exact Or.inl ⟨w, hw, hwC⟩
  obtain ⟨hAS', htA⟩ := sub' A hAS
  obtain ⟨hBS', htB⟩ := sub' B hBS
  by_cases hsB : s ∈ B
  · have hsA : s ∉ A := fun h => Set.disjoint_left.1 hd h hsB
    exact lift hsS htS hst sb sa tb ta (fun e => hsb e.symm) hbB haA hBS' hAS' hd.symm htB htA hsA
      (fA B cB) (fB A hsA cA)
  · exact lift hsS htS hst sa sb ta tb (fun e => hsa e.symm) haA hbB hAS' hBS' hd htA htB hsB
      (fA A cA) (fB B hsB cB)

omit [DecidableEq V] in
theorem Split.mono {S S' : Finset V} {N : V → Finset V} {s t : V} (hS : S' ⊆ S) (h : Split S' N s t) :
    Split S N s t := by
  obtain ⟨A, B, hs, ht, hA, hB, hd, cA, cB⟩ := h
  exact ⟨A, B, hs, ht, hA.trans (Finset.coe_subset.2 hS), hB.trans (Finset.coe_subset.2 hS), hd, cA, cB⟩

omit [DecidableEq V] in

theorem Split.extend {S S' : Finset V} {N N' : V → Finset V} {s t v : V} {E : Set V}
    (hS : S' ⊆ S) (hE : E ⊆ S) (hES : ∀ p ∈ E, p ∈ S' → p = v) (hN : ∀ p, p ≠ v → N' p = N p)
    (key : ∀ C : Set V, v ∈ C → (∃ w ∈ N' v, w ∈ C) → ∀ p, p ∈ E ∨ p = v → ∃ q ∈ N p, q ∈ C ∪ E)
    (h : Split S' N' s t) : Split S N s t := by
  have main : ∀ A B : Set V, A ⊆ S' → B ⊆ S' → Disjoint A B → v ∈ A → (∀ p ∈ A, ∃ w ∈ N' p, w ∈ A) →
      (A ∪ E) ⊆ S ∧ Disjoint (A ∪ E) B ∧ ∀ p ∈ A ∪ E, ∃ w ∈ N p, w ∈ A ∪ E := by
    intro A B hA hB hd hv cA
    refine ⟨Set.union_subset (hA.trans (Finset.coe_subset.2 hS)) hE, ?_, ?_⟩
    · rw [Set.disjoint_left] at hd ⊢
      rintro p (hp | hp) hpB
      · exact hd hp hpB
      · exact hd hv (hES p hp (hB hpB) ▸ hpB)
    · intro p hp
      by_cases hpv : p ∈ E ∨ p = v
      · exact key A hv (cA v hv) p hpv
      · rw [not_or] at hpv
        obtain ⟨w, hw, hwA⟩ := cA p (hp.resolve_right hpv.1)
        exact ⟨w, hN p hpv.2 ▸ hw, Or.inl hwA⟩
  have same : ∀ C : Set V, v ∉ C → (∀ p ∈ C, ∃ w ∈ N' p, w ∈ C) → ∀ p ∈ C, ∃ w ∈ N p, w ∈ C := by
    intro C hv cC p hp
    have := cC p hp
    rwa [hN p (fun e => hv (e ▸ hp))] at this
  obtain ⟨A, B, hs, ht, hA, hB, hd, cA, cB⟩ := h
  by_cases hvA : v ∈ A
  · obtain ⟨h1, h2, h3⟩ := main A B hA hB hd hvA cA
    exact ⟨A ∪ E, B, Or.inl hs, ht, h1, hB.trans (Finset.coe_subset.2 hS), h2, h3,
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_1
      same B (Set.disjoint_left.1 hd hvA) cB⟩
  by_cases hvB : v ∈ B
  · obtain ⟨h1, h2, h3⟩ := main B A hB hA hd.symm hvB cB
    exact ⟨A, B ∪ E, hs, Or.inl ht, hA.trans (Finset.coe_subset.2 hS), h1, h2.symm, same A hvA cA, h3⟩
  · exact ⟨A, B, hs, ht, hA.trans (Finset.coe_subset.2 hS), hB.trans (Finset.coe_subset.2 hS), hd,
      same A hvA cA, same B hvB cB⟩

private theorem wm__gh_jkivilin_36545d7c_1 : True := trivial

theorem dominator (S : Finset V) (N : V → Finset V) (hG : Gr S N)
    (IH : ∀ (S' : Finset V) (N' : V → Finset V), S'.card < S.card → Gr S' N' →
      ∀ u ∈ S', ∀ v ∈ S', u ≠ v → Split S' N' u v)
    (s t : V) (hsS : s ∈ S) (htS : t ∈ S) (hst : s ≠ t) (hNst : t ∈ N s) (hno : ¬ Split S N s t)
    (v : V) (hvS : v ∈ S) (hvs : v ≠ s) (hvt : v ≠ t) (x : V) (hxS : x ∈ S) (hxv : x ≠ v) :
    Relation.ReflTransGen (fun p q => q ∈ N p ∧ q ≠ v) s x := by
  classical
  by_contra hx
  let r : V → V → Prop := fun p q => q ∈ N p ∧ q ≠ v
  let O : Finset V := S.filter fun p => p ≠ v ∧ ¬ Relation.ReflTransGen r s p
  have hOm : ∀ p, p ∈ O ↔ p ∈ S ∧ p ≠ v ∧ ¬ Relation.ReflTransGen r s p := fun p => by simp [O]
  have hxO : x ∈ O := (hOm x).2 ⟨hxS, hxv, hx⟩
  have hvO : v ∉ O := fun h => ((hOm v).1 h).2.1 rfl
  have hsO : s ∉ O := fun h => ((hOm s).1 h).2.2 Relation.ReflTransGen.refl
  have htO : t ∉ O := fun h => ((hOm t).1 h).2.2 (Relation.ReflTransGen.single ⟨hNst, hvt.symm⟩)
  have hOS : O ⊆ S := Finset.filter_subset _ _
  have into : ∀ p ∈ S, p ∉ O → p ≠ v → ∀ q ∈ N p, q ∉ O := by
    intro p hp hpO hpv q hq hqO
    obtain ⟨-, hqv, hqr⟩ := (hOm q).1 hqO
    have hpr : Relation.ReflTransGen r s p := by
      by_contra h
      exact hpO ((hOm p).2 ⟨hp, hpv, h⟩)
    exact hqr (hpr.tail ⟨hq, hqv⟩)
  have lt : ∀ D : Finset V, D ⊆ S → D.Nonempty → (S \ D).card < S.card := by
    intro D hD hne
    exact Finset.card_lt_card (Finset.sdiff_ssubset hD hne)
  have del : ∀ D : Finset V, D ⊆ O → D.Nonempty → (∀ p ∈ S, p ∉ D → ∀ q ∈ N p, q ∉ D) → False := by
    intro D hD hne hin
    refine hno (Split.mono Finset.sdiff_subset (IH (S \ D) N (lt D (hD.trans hOS) hne) ⟨?_, ?_, ?_⟩ s ?_ t ?_ hst))
    · intro p hp q hq
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
      exact Finset.mem_sdiff.2 ⟨hG.sub p h1 hq, hin p h1 h2 q hq⟩
    · exact fun p hp => hG.loop p (Finset.mem_sdiff.1 hp).1
    · exact fun p hp => hG.deg p (Finset.mem_sdiff.1 hp).1
    · exact Finset.mem_sdiff.2 ⟨hsS, fun h => hsO (hD h)⟩
    · exact Finset.mem_sdiff.2 ⟨htS, fun h => htO (hD h)⟩
  have hv' : v ∈ S \ O := Finset.mem_sdiff.2 ⟨hvS, hvO⟩

  have swap : ∀ (M : Finset V) (E : Set V), M ⊆ S \ O → v ∉ M → 3 ≤ M.card → E ⊆ S →
      (∀ p ∈ E, p ∈ S \ O → p = v) →
      (∀ C : Set V, v ∈ C → (∃ w ∈ M, w ∈ C) → ∀ p, p ∈ E ∨ p = v → ∃ q ∈ N p, q ∈ C ∪ E) → False := by
    intro M E hM hvM hMc hE hES key
    let N' : V → Finset V := fun p => if p = v then M else N p
    have hNv : N' v = M := ite_eq_left rfl
    have hNp : ∀ p, p ≠ v → N' p = N p := fun p hp => ite_eq_right hp
    refine hno (Split.extend (S' := S \ O) (N' := N') (v := v) (E := E) Finset.sdiff_subset hE hES hNp ?_
      (IH (S \ O) N' (lt O hOS ⟨x, hxO⟩) ⟨?_, ?_, ?_⟩ s (Finset.mem_sdiff.2 ⟨hsS, hsO⟩) t
        (Finset.mem_sdiff.2 ⟨htS, htO⟩) hst))
    · rw [hNv]; exact key
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
      by_cases hpv : p = v
      · rw [hpv, hNv]; exact hM
      · rw [hNp p hpv]
        exact fun q hq => Finset.mem_sdiff.2 ⟨hG.sub p h1 hq, into p h1 h2 hpv q hq⟩
    · intro p hp
      by_cases hpv : p = v
      · rw [hpv, hNv]; exact hvM
      · rw [hNp p hpv]; exact hG.loop p (Finset.mem_sdiff.1 hp).1
    · intro p hp
      by_cases hpv : p = v
      · rw [hpv, hNv]; exact hMc
      · rw [hNp p hpv]; exact hG.deg p (Finset.mem_sdiff.1 hp).1
  by_cases hcl : ∀ p, p ∈ O ∨ p = v → ∃ q ∈ N p, q ∈ O ∨ q = v
  · refine swap ((S \ O).erase v) (O : Set V) (Finset.erase_subset _ _) (Finset.notMem_erase _ _) ?_
      (Finset.coe_subset.2 hOS) (fun p hp hp' => absurd hp (Finset.mem_sdiff.1 hp').2) ?_
    · have h1 : insert s (N s) ⊆ S \ O := by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact Finset.mem_sdiff.2 ⟨hsS, hsO⟩
        · exact Finset.mem_sdiff.2 ⟨hG.sub s hsS hp, into s hsS hsO hvs.symm p hp⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_insert_of_notMem (hG.loop s hsS)] at h2
      have h3 := hG.deg s hsS
      rw [Finset.card_erase_of_mem hv']
      omega
    · intro C hvC _ p hp
      obtain ⟨q, hq, hqO⟩ := hcl p hp
      rcases hqO with h | rfl
      · exact ⟨q, hq, Or.inr h⟩
      · exact ⟨q, hq, Or.inl hvC⟩
  · push Not at hcl
    obtain ⟨y, hy, hyN⟩ := hcl
    rcases hy with hyO | rfl
    · let r' : V → V → Prop := fun p q => q ∈ N p ∧ q ∈ O
      by_cases hvy : Relation.ReflTransGen r' v y
      · let E : Set V := {p | (p ∈ O ∨ p = v) ∧ Relation.ReflTransGen r' p y}
        refine swap (N y) E ?_ ?_ (hG.deg y (hOS hyO)) ?_ ?_ ?_
        · exact fun q hq => Finset.mem_sdiff.2 ⟨hG.sub y (hOS hyO) hq, (hyN q hq).1⟩
        · exact fun h => (hyN v h).2 rfl
        · rintro p ⟨h | rfl, -⟩
          · exact hOS h
          · exact hvS
        · rintro p ⟨h | h, -⟩ hp
          · exact absurd h (Finset.mem_sdiff.1 hp).2
          · exact h
        · rintro C hvC ⟨w, hw, hwC⟩ p hp
          have hpy : Relation.ReflTransGen r' p y := by
            rcases hp with h | rfl
            · exact h.2
            · exact hvy
          rcases Relation.ReflTransGen.cases_head hpy with rfl | ⟨q, hq, hqy⟩
          · exact ⟨w, hw, Or.inl hwC⟩
          · exact ⟨q, hq.1, Or.inr ⟨Or.inl hq.2, hqy⟩⟩
      · refine del (O.filter fun p => Relation.ReflTransGen r' p y) (Finset.filter_subset _ _)
          ⟨y, Finset.mem_filter.2 ⟨hyO, Relation.ReflTransGen.refl⟩⟩ ?_
        intro p hp hpD q hq hqD
        obtain ⟨hqO, hqy⟩ := Finset.mem_filter.1 hqD
        have hpy : Relation.ReflTransGen r' p y := Relation.ReflTransGen.head ⟨hq, hqO⟩ hqy
        by_cases hpO : p ∈ O
        · exact hpD (Finset.mem_filter.2 ⟨hpO, hpy⟩)
        by_cases hpv : p = v
        · exact hvy (hpv ▸ hpy)
        · exact into p hp hpO hpv q hq hqO
    · refine del O (Finset.Subset.refl _) ⟨x, hxO⟩ ?_
      intro p hp hpO q hq
      by_cases hpv : p = y
      · exact (hyN q (hpv ▸ hq)).1
      · exact into p hp hpO hpv q hq

theorem cover (S : Finset V) (N : V → Finset V) (hG : Gr S N)
    (IH : ∀ (S' : Finset V) (N' : V → Finset V), S'.card < S.card → Gr S' N' →
      ∀ u ∈ S', ∀ v ∈ S', u ≠ v → Split S' N' u v)
    (s t : V) (hsS : s ∈ S) (htS : t ∈ S) (hst : s ≠ t) (hno : ¬ Split S N s t)
    (x y : V) (hx : x ∈ S) (hy : y ∈ N x) (h1 : ¬ (x = s ∧ y = t)) (h2 : ¬ (x = t ∧ y = s)) :
    ∃ w ∈ S, w ≠ x ∧ w ≠ y ∧ x ∈ N w ∧ y ∈ N w := by
  by_contra hc
  push Not at hc
  have hyS : y ∈ S := hG.sub x hx hy
  have hyx : y ≠ x := fun e => hG.loop x hx (e ▸ hy)
  have hcard : 5 ≤ S.card := by
    by_contra hlt
    have full : ∀ v ∈ S, N v = S.erase v := by
      intro v hv
      apply Finset.eq_of_subset_of_card_le
      · exact fun w hw => Finset.mem_erase.2 ⟨fun e => hG.loop v hv (e ▸ hw), hG.sub v hv hw⟩
      · have := hG.deg v hv
        rw [Finset.card_erase_of_mem hv]; omega
    have hc3 := hG.deg x hx
    obtain ⟨w, hw, hwy⟩ := Finset.exists_mem_ne (s := N x) (by omega) y
    have hwS := hG.sub x hx hw
    have hwx : w ≠ x := fun e => hG.loop x hx (e ▸ hw)
    refine hc w hwS hwx hwy ?_ ?_
    · rw [full w hwS]; exact Finset.mem_erase.2 ⟨hwx.symm, hx⟩
    · rw [full w hwS]; exact Finset.mem_erase.2 ⟨hwy.symm, hyS⟩
  let N' : V → Finset V := fun v =>
    if v = y ∧ x ∈ N y then (S.erase x).erase y else if x ∈ N v then insert y ((N v).erase x) else N v
  let f : V → V := fun p => if p = x then y else p
  have fx : f x = y := ite_eq_left rfl
  have fp : ∀ p, p ≠ x → f p = p := fun p hp => ite_eq_right hp
  have hyS' : y ∈ S.erase x := Finset.mem_erase.2 ⟨hyx, hyS⟩
  have fS : ∀ p ∈ S, f p ∈ S.erase x := by
    intro p hp
    by_cases e : p = x
    · rw [e, fx]; exact hyS'
    · rw [fp p e]; exact Finset.mem_erase.2 ⟨e, hp⟩
  have hG' : Gr (S.erase x) N' := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv w hw
      obtain ⟨hvx, hvS⟩ := Finset.mem_erase.1 hv
      simp only [N'] at hw
      split_ifs at hw with c1 c2
      · exact Finset.mem_of_mem_erase hw
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hyS'
        · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hw).1, hG.sub v hvS (Finset.mem_erase.1 hw).2⟩
      · exact Finset.mem_erase.2 ⟨fun e => c2 (e ▸ hw), hG.sub v hvS hw⟩
    · intro v hv hw
      obtain ⟨hvx, hvS⟩ := Finset.mem_erase.1 hv
      have hl := hG.loop v hvS
      simp only [N'] at hw
      split_ifs at hw with c1 c2
      · exact (Finset.mem_erase.1 hw).1 c1.1
      · rcases Finset.mem_insert.1 hw with e | hw
        · exact c1 ⟨e, e ▸ c2⟩
        · exact hl (Finset.mem_erase.1 hw).2
      · exact hl hw
    · intro v hv
      obtain ⟨hvx, hvS⟩ := Finset.mem_erase.1 hv
      have hdeg := hG.deg v hvS
      simp only [N']
      split_ifs with c1 c2
      · rw [Finset.card_erase_of_mem hyS', Finset.card_erase_of_mem hx]; omega
      · have hvy : v ≠ y := fun e => c1 ⟨e, e ▸ c2⟩
        have hy' : y ∉ (N v).erase x := fun h => hc v hvS hvx hvy c2 (Finset.mem_erase.1 h).2
        rw [Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem c2]; omega
      · exact hdeg
  have hff : f s ≠ f t := by
    by_cases e1 : s = x
    · have e2 : t ≠ x := fun e => hst (e1.trans e.symm)
      rw [e1, fx, fp t e2]
      exact fun e => h1 ⟨e1.symm, e⟩
    · rw [fp s e1]
      by_cases e2 : t = x
      · rw [e2, fx]
        exact fun e => h2 ⟨e2.symm, e.symm⟩
      · rw [fp t e2]; exact hst
  obtain ⟨A, B, hsA, htB, hA, hB, hd, cA, cB⟩ := IH (S.erase x) N' (Finset.card_erase_lt_of_mem hx) hG'
    (f s) (fS s hsS) (f t) (fS t htS) hff
  have close : ∀ C : Set V, C ⊆ (S.erase x : Finset V) → (∀ v ∈ C, ∃ w ∈ N' v, w ∈ C) →
      ∀ v ∈ {p | p ∈ S ∧ f p ∈ C}, ∃ w ∈ N v, w ∈ {p | p ∈ S ∧ f p ∈ C} := by
    rintro C hC cC v ⟨hvS, hv⟩
    by_cases e : v = x
    · subst e
      rw [fx] at hv
      exact ⟨y, hy, hyS, by rw [fp y hyx]; exact hv⟩
    rw [fp v e] at hv
    have inx : ∀ u, x ∈ N u → y ∈ C → u = v → ∃ w ∈ N v, w ∈ {p | p ∈ S ∧ f p ∈ C} := by
      rintro u hu hyC rfl
      exact ⟨x, hu, hx, by rw [fx]; exact hyC⟩
    by_cases c1 : v = y ∧ x ∈ N y
    · exact inx y c1.2 (c1.1 ▸ hv) c1.1.symm
    obtain ⟨w, hw, hwC⟩ := cC v hv
    have hwx : w ≠ x := (Finset.mem_erase.1 (hC hwC)).1
    simp only [N', ite_eq_right c1] at hw
    split_ifs at hw with c2
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact inx v c2 hwC rfl
      · have hwN := (Finset.mem_erase.1 hw).2
        exact ⟨w, hwN, hG.sub v hvS hwN, by rw [fp w hwx]; exact hwC⟩
    · exact ⟨w, hw, hG.sub v hvS hw, by rw [fp w hwx]; exact hwC⟩
  refine hno ⟨{p | p ∈ S ∧ f p ∈ A}, {p | p ∈ S ∧ f p ∈ B}, ⟨hsS, hsA⟩, ⟨htS, htB⟩, fun p hp => hp.1, fun p hp => hp.1, ?_,
    close A hA cA, close B hB cB⟩
  rw [Set.disjoint_left] at hd ⊢
  exact fun p hp hp' => hd hp.2 hp'.2

end TwoWalkers

namespace TwoWalkers

variable {V : Type*}

def Go (r : V → V → Prop) (X : Set V) (a b : V) : Prop :=
  a ∈ X ∧ Relation.ReflTransGen (fun u v => r u v ∧ v ∈ X) a b

theorem Go.mem {r : V → V → Prop} {X : Set V} {a b : V} (h : Go r X a b) : b ∈ X := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl => exact ha
  | tail _ h _ => exact h.2

theorem Go.refl {r : V → V → Prop} {X : Set V} {a : V} (h : a ∈ X) : Go r X a a := ⟨h, .refl⟩

-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_2
private theorem wm__gh_jkivilin_36545d7c_2 : True := trivial

theorem Go.tail {r : V → V → Prop} {X : Set V} {a b c : V} (h : Go r X a b) (hr : r b c) (hc : c ∈ X) : Go r X a c :=
  ⟨h.1, h.2.tail ⟨hr, hc⟩⟩

theorem Go.trans {r : V → V → Prop} {X : Set V} {a b c : V} (h : Go r X a b) (h' : Go r X b c) : Go r X a c :=
  ⟨h.1, h.2.trans h'.2⟩

theorem Go.head {r : V → V → Prop} {X : Set V} {a b c : V} (ha : a ∈ X) (hr : r a b) (h : Go r X b c) : Go r X a c :=
  ⟨ha, .head ⟨hr, h.1⟩ h.2⟩

theorem Go.mono {r r' : V → V → Prop} {X Y : Set V} {a b : V} (h : Go r X a b) (hr : ∀ u v, r u v → r' u v) (hX : X ⊆ Y) :
    Go r' Y a b :=
  ⟨hX h.1, Relation.ReflTransGen.mono (fun _ _ h => ⟨hr _ _ h.1, hX h.2⟩) _ _ h.2⟩

def Link (r : V → V → Prop) (A B : Set V) : Prop :=
  ∃ X Y : Set V, Disjoint X Y ∧ (∃ a ∈ A, ∃ b ∈ B, Go r X a b) ∧ ∃ a ∈ A, ∃ b ∈ B, Go r Y a b

theorem Go.upto {r : V → V → Prop} {X α : Set V} {z a b : V} (h : Go r X a b) (ha : a ≠ z → a ∈ α)
    (hα : ∀ u ∈ α, ∀ v, r u v → v ≠ z → v ∈ α) :
    (b ≠ z ∧ Go r (X ∩ α) a b) ∨ (z ∈ X ∧ Go r (X ∩ (α ∪ {z})) a z) := by
  obtain ⟨haX, h⟩ := h
  induction h with
  | refl =>
    by_cases e : a = z
    · subst e
      exact Or.inr ⟨haX, Go.refl ⟨haX, Or.inr rfl⟩⟩
    · exact Or.inl ⟨e, Go.refl ⟨haX, ha e⟩⟩
  | tail _ h ih =>
    rename_i m c _
    rcases ih with ⟨hm, hg⟩ | h'
    · by_cases e : c = z
      · subst e
        exact Or.inr ⟨h.2, (hg.mono (fun _ _ h => h) (Set.inter_subset_inter_right X Set.subset_union_left)).tail h.1 ⟨h.2, Or.inr rfl⟩⟩
      · exact Or.inl ⟨e, hg.tail h.1 ⟨h.2, hα m hg.mem.2 c h.1 e⟩⟩
    · exact Or.inr h'

theorem Go.from {r : V → V → Prop} {X β : Set V} {z a b : V} (h : Go r X a b) (hb : b ≠ z → b ∈ β)
    (hβ : ∀ v ∈ β, ∀ u, r u v → u ≠ z → u ∈ β) :
    (a ≠ z ∧ Go r (X ∩ β) a b) ∨ (z ∈ X ∧ Go r (X ∩ (β ∪ {z})) z b) := by
  have hbX := h.mem
  obtain ⟨haX, h⟩ := h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    by_cases e : b = z
    · subst e
      exact Or.inr ⟨hbX, Go.refl ⟨hbX, Or.inr rfl⟩⟩
    · exact Or.inl ⟨e, Go.refl ⟨hbX, hb e⟩⟩
  | head h _ ih =>
    rename_i m c _
    rcases ih h.2 with ⟨hc, hg⟩ | h'
    · by_cases e : m = z
      · subst e
        exact Or.inr ⟨haX, Go.head ⟨haX, Or.inr rfl⟩ h.1 (hg.mono (fun _ _ h => h) (Set.inter_subset_inter_right X Set.subset_union_left))⟩
      · exact Or.inl ⟨e, Go.head ⟨haX, hβ c hg.1.2 m h.1 e⟩ h.1 hg⟩
    · exact Or.inr h'

theorem Go.cut_tail [DecidableEq V] {E : Finset (V × V)} {u v a b : V} {X : Set V}
    (h : Go (fun p q => (p, q) ∈ insert (u, v) E) X a b) :
    Go (fun p q => (p, q) ∈ E) X a b ∨ Go (fun p q => (p, q) ∈ E) X a u := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl => exact Or.inl (Go.refl ha)
  | tail _ h ih =>
    rcases ih with hg | hg
    · rcases Finset.mem_insert.1 h.1 with e | he
      · rw [Prod.mk.injEq] at e
        exact Or.inr (e.1 ▸ hg)
      · exact Or.inl (hg.tail he h.2)
    · exact Or.inr hg

theorem Go.cut_head [DecidableEq V] {E : Finset (V × V)} {u v a b : V} {X : Set V}
    (h : Go (fun p q => (p, q) ∈ insert (u, v) E) X a b) :
    Go (fun p q => (p, q) ∈ E) X a b ∨ Go (fun p q => (p, q) ∈ E) X v b := by
  obtain ⟨ha, h⟩ := h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl (Go.refl ha)
  | head h _ ih =>
    rcases ih h.2 with hg | hg
    · rcases Finset.mem_insert.1 h.1 with e | he
      · rw [Prod.mk.injEq] at e
        exact Or.inr (e.2 ▸ hg)
      · exact Or.inl (Go.head ha he hg)
    · exact Or.inr hg

theorem menger [DecidableEq V] [Nonempty V] (E : Finset (V × V)) (A B : Set V)
    (h : ∀ z : V, ∃ a ∈ A, ∃ b ∈ B, Go (fun u v => (u, v) ∈ E) {w | w ≠ z} a b) : Link (fun u v => (u, v) ∈ E) A B := by
  induction E using Finset.induction_on generalizing A B with
  | empty =>
    have triv : ∀ z : V, ∃ a ∈ A, a ∈ B ∧ a ≠ z := by
      intro z
      obtain ⟨a, ha, b, hb, h1, h2⟩ := h z
      rcases Relation.ReflTransGen.cases_head h2 with e | ⟨c, hc, -⟩
      · exact ⟨a, ha, e ▸ hb, h1⟩
      · exact absurd hc.1 (Finset.notMem_empty _)
    obtain ⟨z⟩ := ‹Nonempty V›
    obtain ⟨a, haA, haB, -⟩ := triv z
    obtain ⟨b, hbA, hbB, hb⟩ := triv a
    exact ⟨{a}, {b}, by simpa using hb.symm, ⟨a, haA, a, haB, Go.refl rfl⟩, ⟨b, hbA, b, hbB, Go.refl rfl⟩⟩
  | insert e E he ih =>
    obtain ⟨u, v⟩ := e
    let r : V → V → Prop := fun p q => (p, q) ∈ E
    have hsub : ∀ p q, r p q → (p, q) ∈ insert (u, v) E := fun p q h => Finset.mem_insert_of_mem h
    by_cases hall : ∀ z : V, ∃ a ∈ A, ∃ b ∈ B, Go r {w | w ≠ z} a b
    · obtain ⟨X, Y, hd, ⟨a, ha, b, hb, hg⟩, ⟨a', ha', b', hb', hg'⟩⟩ := ih A B hall
      exact ⟨X, Y, hd, ⟨a, ha, b, hb, hg.mono hsub subset_rfl⟩, ⟨a', ha', b', hb', hg'.mono hsub subset_rfl⟩⟩
    push Not at hall
    obtain ⟨z, hz⟩ := hall
    have hA : ∃ X Y : Set V, Disjoint X Y ∧ (∃ a ∈ A, Go r X a z) ∧ ∃ a ∈ A, Go r Y a u := by
      obtain ⟨X, Y, hd, ⟨a, ha, b, hb, hg⟩, ⟨a', ha', b', hb', hg'⟩⟩ := ih A {z, u} (by
        intro w
        obtain ⟨a, ha, b, hb, hg⟩ := h w
        rcases hg.cut_tail with hg | hg
        · rcases hg.upto (z := z) (α := {m | m ≠ z}) id (fun _ _ _ _ h => h) with ⟨-, h'⟩ | ⟨-, h'⟩
          · exact absurd (h'.mono (fun _ _ h => h) Set.inter_subset_right) (hz a ha b hb)
          · exact ⟨a, ha, z, Or.inl rfl, h'.mono (fun _ _ h => h) Set.inter_subset_left⟩
        · exact ⟨a, ha, u, Or.inr rfl, hg⟩)
      rw [Set.disjoint_left] at hd
      rcases hb with rfl | rfl <;> rcases hb' with e | e
      · exact absurd (e ▸ hg'.mem) (hd hg.mem)
      · exact ⟨X, Y, Set.disjoint_left.2 hd, ⟨a, ha, hg⟩, ⟨a', ha', e ▸ hg'⟩⟩
      · exact ⟨Y, X, (Set.disjoint_left.2 hd).symm, ⟨a', ha', e ▸ hg'⟩, ⟨a, ha, hg⟩⟩
      · exact absurd (e ▸ hg'.mem) (hd hg.mem)
    have hB : ∃ X Y : Set V, Disjoint X Y ∧ (∃ b ∈ B, Go r X z b) ∧ ∃ b ∈ B, Go r Y v b := by
      obtain ⟨X, Y, hd, ⟨a, ha, b, hb, hg⟩, ⟨a', ha', b', hb', hg'⟩⟩ := ih {z, v} B (by
        intro w
        obtain ⟨a, ha, b, hb, hg⟩ := h w
        rcases hg.cut_head with hg | hg
        · rcases hg.from (z := z) (β := {m | m ≠ z}) id (fun _ _ _ _ h => h) with ⟨-, h'⟩ | ⟨-, h'⟩
          · exact absurd (h'.mono (fun _ _ h => h) Set.inter_subset_right) (hz a ha b hb)
          · exact ⟨z, Or.inl rfl, b, hb, h'.mono (fun _ _ h => h) Set.inter_subset_left⟩
        · exact ⟨v, Or.inr rfl, b, hb, hg⟩)
      rw [Set.disjoint_left] at hd
      rcases ha with rfl | rfl <;> rcases ha' with e | e
      · exact absurd (e ▸ hg'.1) (hd hg.1)
      · exact ⟨X, Y, Set.disjoint_left.2 hd, ⟨b, hb, hg⟩, ⟨b', hb', e ▸ hg'⟩⟩
      · exact ⟨Y, X, (Set.disjoint_left.2 hd).symm, ⟨b', hb', e ▸ hg'⟩, ⟨b, hb, hg⟩⟩
      · exact absurd (e ▸ hg'.1) (hd hg.1)
    let α : Set V := {m | ∃ a ∈ A, Go r {w | w ≠ z} a m}
    let β : Set V := {m | ∃ b ∈ B, Go r {w | w ≠ z} m b}
    have hαβ : ∀ m, m ∈ α → m ∈ β → False := by
      rintro m ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
      exact hz a ha b hb (h1.trans h2)
    have hα : ∀ p ∈ α, ∀ q, r p q → q ≠ z → q ∈ α := by
      rintro p ⟨a, ha, h1⟩ q hq hqz
      exact ⟨a, ha, h1.tail hq hqz⟩
    have hβ : ∀ q ∈ β, ∀ p, r p q → p ≠ z → p ∈ β := by
      rintro q ⟨b, hb, h1⟩ p hp hpz
      exact ⟨b, hb, Go.head hpz hp h1⟩
    have hzα : z ∉ α := by rintro ⟨a, ha, h1⟩; exact h1.mem rfl
    have hzβ : z ∉ β := by rintro ⟨a, ha, h1⟩; exact h1.1 rfl
    obtain ⟨X1, Y1, hd1, ⟨a1, ha1, g1⟩, ⟨a2, ha2, g2⟩⟩ := hA
    obtain ⟨X2, Y2, hd2, ⟨b1, hb1, k1⟩, ⟨b2, hb2, k2⟩⟩ := hB
    rw [Set.disjoint_left] at hd1 hd2
    have hzY1 : z ∉ Y1 := hd1 g1.mem
    have hzY2 : z ∉ Y2 := hd2 k1.1
    have P1 : Go r (X1 ∩ (α ∪ {z})) a1 z :=
      ((g1.upto (α := α) (fun h => ⟨a1, ha1, Go.refl h⟩) hα).resolve_left (fun h => h.1 rfl)).2
    have P2 : Go r (Y1 ∩ α) a2 u :=
      ((g2.upto (z := z) (α := α) (fun h => ⟨a2, ha2, Go.refl h⟩) hα).resolve_right (fun h => hzY1 h.1)).2
    have Q1 : Go r (X2 ∩ (β ∪ {z})) z b1 :=
      ((k1.from (β := β) (fun h => ⟨b1, hb1, Go.refl h⟩) hβ).resolve_left (fun h => h.1 rfl)).2
    have Q2 : Go r (Y2 ∩ β) v b2 :=
      ((k2.from (z := z) (β := β) (fun h => ⟨b2, hb2, Go.refl h⟩) hβ).resolve_right (fun h => hzY2 h.1)).2
    refine ⟨X1 ∩ (α ∪ {z}) ∪ X2 ∩ (β ∪ {z}), Y1 ∩ α ∪ Y2 ∩ β, ?_, ⟨a1, ha1, b1, hb1, ?_⟩, ⟨a2, ha2, b2, hb2, ?_⟩⟩
    · rw [Set.disjoint_left]
      rintro m (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact hd1 h1 h3
      · exact hαβ m h2 h4
      · exact hzα (h2 ▸ h4)
      · exact hzβ (h2 ▸ h4)
      · exact hαβ m h4 h2
      · exact hd2 h1 h3
      · exact hzα (h2 ▸ h4)
      · exact hzβ (h2 ▸ h4)
    · exact (P1.mono hsub Set.subset_union_left).trans (Q1.mono hsub Set.subset_union_right)
    · exact (P2.mono hsub Set.subset_union_left).trans
        (Go.head (P2.mono hsub Set.subset_union_left).mem (Finset.mem_insert_self _ _) (Q2.mono hsub Set.subset_union_right))

end TwoWalkers

namespace TwoWalkers

variable {V : Type*}

def On (r : V → V → Prop) (X : Set V) (p e : V) : Set V := {m | Go r X p m ∧ Go r X m e}

theorem On.sub {r : V → V → Prop} {X : Set V} {p e m : V} (h : m ∈ On r X p e) : m ∈ X := h.2.1
theorem On.start {r : V → V → Prop} {X : Set V} {p e : V} (h : Go r X p e) : p ∈ On r X p e := ⟨Go.refl h.1, h⟩
theorem On.next {r : V → V → Prop} {X : Set V} {p e m : V} (h : m ∈ On r X p e) :
    m = e ∨ ∃ c, r m c ∧ c ∈ On r X p e := by
  obtain ⟨h1, hm, h2⟩ := h
  rcases Relation.ReflTransGen.cases_head h2 with h | ⟨c, hc, hce⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, hc.1, h1.tail hc.1 hc.2, hc.2, hce⟩

theorem menger_rel [Nonempty V] (S : Finset V) (r : V → V → Prop) (hr : ∀ u v, r u v → u ∈ S ∧ v ∈ S) (A B : Set V)
    (h : ∀ z : V, ∃ a ∈ A, ∃ b ∈ B, Go r {w | w ≠ z} a b) : Link r A B := by
  classical
  let E : Finset (V × V) := (S ×ˢ S).filter fun e => r e.1 e.2
  have hE : (fun u v => (u, v) ∈ E) = r := by
    funext u v
    apply propext
    simp only [E, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun h => h.2, fun h => ⟨hr u v h, h⟩⟩
  have := menger E A B (by rw [hE]; exact h)
  rwa [hE] at this

variable [DecidableEq V]

theorem exists_closed (N : V → Finset V) (X : Finset V) (hne : X.Nonempty) (h : ∀ x ∈ X, ∃ w ∈ X, x ∈ N w) :
    ∃ K : Finset V, K ⊆ X ∧ K.Nonempty ∧ ∀ v ∈ K, ∃ w ∈ N v, w ∈ K := by
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases hc : ∀ v ∈ X, ∃ w ∈ N v, w ∈ X
    · exact ⟨X, subset_rfl, hne, hc⟩
    push Not at hc
    obtain ⟨v, hv, hvN⟩ := hc
    obtain ⟨w, hw, hwv⟩ := h v hv
    have hwne : w ≠ v := fun e => hvN v (e ▸ hwv) hv
    obtain ⟨K, hK, hKne, hKc⟩ := ih (X.erase v) (Finset.erase_ssubset hv) ⟨w, Finset.mem_erase.2 ⟨hwne, hw⟩⟩ (by
      intro x hx
      obtain ⟨hxv, hxX⟩ := Finset.mem_erase.1 hx
      obtain ⟨u, hu, hux⟩ := h x hxX
      exact ⟨u, Finset.mem_erase.2 ⟨fun e => hvN x (e ▸ hux) hxX, hu⟩, hux⟩)
    exact ⟨K, hK.trans (Finset.erase_subset _ _), hKne, hKc⟩

structure Shape (S : Finset V) (N : V → Finset V) (s t a b d a3 b3 : V) (R : Set V) : Prop where
  gr : Gr S N
  ih : ∀ (S' : Finset V) (N' : V → Finset V), S'.card < S.card → Gr S' N' →
      ∀ u ∈ S', ∀ v ∈ S', u ≠ v → Split S' N' u v
  no : ¬ Split S N s t
  sS : s ∈ S
  tS : t ∈ S
  st : s ≠ t
  sd : s ≠ d
  tb : t ≠ b
  bd : b ≠ d
  Ns : N s = {t, a, b}
  Nt : N t = {s, a, d}
  Na : N a = {b, d, a3}
  Nb : N b = {d, t, b3}
  Nd : ∀ w ∈ N d, w ∈ R
  Rdef : ∀ v, v ∈ R ↔ v ∈ S ∧ v ≠ s ∧ v ≠ t ∧ v ≠ a ∧ v ≠ b ∧ v ≠ d
  a3R : a3 ∈ R
  b3R : b3 ∈ R
  Rt : ∀ r ∈ R, t ∉ N r
  Rab : ∀ r ∈ R, a ∈ N r → b ∉ N r
  Rad : ∀ r ∈ R, a ∈ N r → d ∉ N r
  Rbd : ∀ r ∈ R, b ∈ N r → d ∉ N r
  two : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ s ∈ N x ∧ s ∈ N y
  reach : ∀ r ∈ R, ∃ p, (p = a3 ∨ p = d) ∧ Go (fun u v => v ∈ N u ∧ (u ∈ R ∨ u = d) ∧ (v ∈ R ∨ v = d)) Set.univ p r
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_3

namespace Shape

variable {S : Finset V} {N : V → Finset V} {s t a b d a3 b3 : V} {R : Set V}

private theorem wm__gh_jkivilin_36545d7c_3 : True := trivial

def A (N : V → Finset V) (d : V) (R : Set V) (u v : V) : Prop := v ∈ N u ∧ (u ∈ R ∨ u = d) ∧ (v ∈ R ∨ v = d)

theorem facts (h : Shape S N s t a b d a3 b3 R) :
    a ∈ S ∧ b ∈ S ∧ d ∈ S ∧ s ≠ a ∧ s ≠ b ∧ t ≠ a ∧ t ≠ d ∧ a ≠ b ∧ a ≠ d := by
  have ha : a ∈ N s := by simp [h.Ns]
  have hb : b ∈ N s := by simp [h.Ns]
  have hd : d ∈ N t := by simp [h.Nt]
  have ha' : a ∈ N t := by simp [h.Nt]
  have hab : b ∈ N a := by simp [h.Na]
  have had : d ∈ N a := by simp [h.Na]
  have aS := h.gr.sub s h.sS ha
  have l := fun v hv => h.gr.loop v hv
  refine ⟨aS, h.gr.sub s h.sS hb, h.gr.sub t h.tS hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun e => l s h.sS (e ▸ ha)
  · exact fun e => l s h.sS (e ▸ hb)
  · exact fun e => l t h.tS (e ▸ ha')
  · exact fun e => l t h.tS (e ▸ hd)
  · exact fun e => l a aS (e ▸ hab)
  · exact fun e => l a aS (e ▸ had)

theorem RS (h : Shape S N s t a b d a3 b3 R) {v : V} (hv : v ∈ R) : v ∈ S := ((h.Rdef v).1 hv).1
theorem dR (h : Shape S N s t a b d a3 b3 R) : d ∉ R := fun hd => ((h.Rdef d).1 hd).2.2.2.2.2 rfl
theorem sR (h : Shape S N s t a b d a3 b3 R) : s ∉ R := fun hd => ((h.Rdef s).1 hd).2.1 rfl
theorem tR (h : Shape S N s t a b d a3 b3 R) : t ∉ R := fun hd => ((h.Rdef t).1 hd).2.2.1 rfl
theorem aR (h : Shape S N s t a b d a3 b3 R) : a ∉ R := fun hd => ((h.Rdef a).1 hd).2.2.2.1 rfl
theorem bR (h : Shape S N s t a b d a3 b3 R) : b ∉ R := fun hd => ((h.Rdef b).1 hd).2.2.2.2.1 rfl

theorem inS (h : Shape S N s t a b d a3 b3 R) {v : V} (hv : v ∈ S) :
    v = s ∨ v = t ∨ v = a ∨ v = b ∨ v = d ∨ v ∈ R := by
  by_contra hc
  push Not at hc
  exact hc.2.2.2.2.2 ((h.Rdef v).2 ⟨hv, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)

def Pre (N : V → Finset V) (d a3 : V) (R : Set V) (z : V) : Set V :=
  {m | ∃ p, (p = a3 ∨ p = d) ∧ Go (A N d R) {w | w ≠ z} p m}

theorem pre_rd (h : Shape S N s t a b d a3 b3 R) {z m : V} (hm : m ∈ Pre N d a3 R z) : m ∈ R ∨ m = d := by
  obtain ⟨p, hp, -, hg⟩ := hm
  rcases Relation.ReflTransGen.cases_tail hg with e | ⟨c, -, hc⟩
  · rcases hp with rfl | rfl
    · exact Or.inl (e ▸ h.a3R)
    · exact Or.inr e
  · exact hc.1.2.2

omit [DecidableEq V] in
theorem pre_step {z m c : V} (hm : m ∈ Pre N d a3 R z) (hc : c ∈ N m) (hmr : m ∈ R ∨ m = d) (hcr : c ∈ R ∨ c = d) (hz : c ≠ z) :
    c ∈ Pre N d a3 R z := by
  obtain ⟨p, hp, hg⟩ := hm
  exact ⟨p, hp, hg.tail ⟨hc, hmr, hcr⟩ hz⟩

omit [DecidableEq V] in
theorem pre_ne {z m : V} (hm : m ∈ Pre N d a3 R z) : m ≠ z := by
  obtain ⟨p, hp, hg⟩ := hm
  exact hg.mem

theorem split_false (h : Shape S N s t a b d a3 b3 R) (X Y : Set V) (hs : s ∈ X) (ht : t ∈ Y)
    (hX : ∀ v ∈ X, v ∈ S) (hY : ∀ v ∈ Y, v ∈ S) (hd : ∀ v ∈ X, v ∉ Y)
    (cX : ∀ v ∈ X, ∃ w ∈ N v, w ∈ X) (cY : ∀ v ∈ Y, ∃ w ∈ N v, w ∈ Y) : False :=
  h.no ⟨X, Y, hs, ht, hX, hY, Set.disjoint_left.2 hd, cX, cY⟩

theorem cut_path (h : Shape S N s t a b d a3 b3 R) (z x : V) (hz : z ∈ R ∨ z = d) (hxR : x ∈ R) (hxz : x ≠ z)
    (hxP : x ∉ Pre N d a3 R z) : Go (A N d R) {w | w ∈ R ∧ w ≠ z ∧ w ∉ Pre N d a3 R z} b3 x := by
  obtain ⟨aS, bS, dS, sa, sb, ta, td, ab, ad⟩ := h.facts
  have zs : z ≠ s := by rintro rfl; exact hz.elim h.sR h.sd
  have zt : z ≠ t := by rintro rfl; exact hz.elim h.tR td
  have zS : z ∈ S := hz.elim h.RS (fun e => e ▸ dS)
  have path := dominator S N h.gr h.ih s t h.sS h.tS h.st (by simp [h.Ns]) h.no z zS zs zt x (h.RS hxR) hxz
  let W : Set V := {w | w ∈ R ∧ w ≠ z ∧ w ∉ Pre N d a3 R z}
  have key : ∀ m, Relation.ReflTransGen (fun p q => q ∈ N p ∧ q ≠ z) s m → m ∈ S ∧ m ≠ z ∧
      (m ∈ R → m ∈ Pre N d a3 R z ∨ Go (A N d R) W b3 m) := by
    intro m hm
    induction hm with
    | refl => exact ⟨h.sS, zs.symm, fun hs => absurd hs h.sR⟩
    | tail _ hc ih =>
      rename_i m c _
      obtain ⟨hmS, hmz, ih⟩ := ih
      obtain ⟨hcN, hcz⟩ := hc
      refine ⟨h.gr.sub m hmS hcN, hcz, fun hcR => ?_⟩
      by_cases hcP : c ∈ Pre N d a3 R z
      · exact Or.inl hcP
      have hcW : c ∈ W := ⟨hcR, hcz, hcP⟩
      rcases h.inS hmS with e | e | e | e | e | hmR
      · rw [e, h.Ns] at hcN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
        rcases hcN with e | e | e
        · exact absurd (e ▸ hcR) h.tR
        · exact absurd (e ▸ hcR) h.aR
        · exact absurd (e ▸ hcR) h.bR
      · rw [e, h.Nt] at hcN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
        rcases hcN with e | e | e
        · exact absurd (e ▸ hcR) h.sR
        · exact absurd (e ▸ hcR) h.aR
        · exact absurd (e ▸ hcR) h.dR
      · rw [e, h.Na] at hcN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
        rcases hcN with e | e | e
        · exact absurd (e ▸ hcR) h.bR
        · exact absurd (e ▸ hcR) h.dR
        · subst e
          exact absurd ⟨c, Or.inl rfl, Go.refl hcz⟩ hcP
      · rw [e, h.Nb] at hcN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
        rcases hcN with e | e | e
        · exact absurd (e ▸ hcR) h.dR
        · exact absurd (e ▸ hcR) h.tR
        · subst e
          exact Or.inr (Go.refl hcW)
      · by_cases hzd : z = d
        · exact absurd (e.trans hzd.symm) hmz
        · exact absurd (pre_step (z := z) ⟨d, Or.inr rfl, Go.refl (Ne.symm hzd)⟩ (e ▸ hcN) (Or.inr rfl) (Or.inl hcR) hcz) hcP
      · rcases ih hmR with hmP | hmW
        · exact absurd (pre_step hmP hcN (Or.inl hmR) (Or.inl hcR) hcz) hcP
        · exact Or.inr (hmW.tail ⟨hcN, Or.inl hmR, Or.inl hcR⟩ hcW)
  exact ((key x path).2.2 hxR).resolve_left hxP

theorem pre_closed (h : Shape S N s t a b d a3 b3 R) (z : V)
    (hbad : ∀ v ∈ Pre N d a3 R z, s ∈ N v → b ∈ N v → ∃ w ∈ N v, w ∈ R ∧ w ≠ z) :
    ∀ v ∈ ({t, a} ∪ Pre N d a3 R z : Set V), ∃ w ∈ N v, w ∈ ({t, a} ∪ Pre N d a3 R z : Set V) := by
  obtain ⟨aS, bS, dS, -⟩ := h.facts
  have a3d : a3 ≠ d := fun e => h.dR (e ▸ h.a3R)
  have dPre : z ≠ d → d ∈ Pre N d a3 R z := fun e => ⟨d, Or.inr rfl, Go.refl e.symm⟩
  have aPre : z ≠ a3 → a3 ∈ Pre N d a3 R z := fun e => ⟨a3, Or.inl rfl, Go.refl e.symm⟩
  rintro v ((e | e) | hv)
  · rw [Set.mem_singleton_iff.1 e] at *
    exact ⟨a, by simp [h.Nt], Or.inl (Or.inr rfl)⟩
  · rw [Set.mem_singleton_iff.1 e] at *
    by_cases e : z = a3
    · exact ⟨d, by simp [h.Na], Or.inr (dPre (fun e' => a3d (e.symm.trans e')))⟩
    · exact ⟨a3, by simp [h.Na], Or.inr (aPre e)⟩
  rcases h.pre_rd hv with hvR | hvd
  · by_cases hva : a ∈ N v
    · exact ⟨a, hva, Or.inl (Or.inr rfl)⟩
    by_cases hvd : d ∈ N v ∧ z ≠ d
    · exact ⟨d, hvd.1, Or.inr (dPre hvd.2)⟩
    by_contra hno
    have hR : ∀ w ∈ N v, w ∈ R → w = z := by
      intro w hw hwR
      by_contra hwz
      exact hno ⟨w, hw, Or.inr (pre_step hv hw (Or.inl hvR) (Or.inl hwR) hwz)⟩
    have hdeg := h.gr.deg v (h.RS hvR)
    have hmem : ∀ w ∈ N v, w = s ∨ w = b ∨ w = d ∨ w = z := by
      intro w hw
      rcases h.inS (h.gr.sub v (h.RS hvR) hw) with e | e | e | e | e | e
      · exact Or.inl e
      · exact absurd (e ▸ hw) (h.Rt v hvR)
      · exact absurd (e ▸ hw) hva
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (hR w hw e)))
    have two : ∀ p q : V, N v ⊆ {p, q} → False := by
      intro p q hpq
      have := (Finset.card_le_card hpq).trans Finset.card_le_two
      omega
    by_cases hdv : d ∈ N v
    · have hzd : z = d := by
        by_contra hzd
        exact hvd ⟨hdv, hzd⟩
      refine two s d fun w hw => ?_
      rcases hmem w hw with e | e | e | e
      · simp [e]
      · exact absurd hdv (h.Rbd v hvR (e ▸ hw))
      · simp [e]
      · simp [e, hzd]
    by_cases hsv : s ∈ N v
    · by_cases hbv : b ∈ N v
      · obtain ⟨w, hw, hwR, hwz⟩ := hbad v hv hsv hbv
        exact hwz (hR w hw hwR)
      · refine two s z fun w hw => ?_
        rcases hmem w hw with e | e | e | e
        · simp [e]
        · exact absurd (e ▸ hw) hbv
        · exact absurd (e ▸ hw) hdv
        · simp [e]
    · refine two b z fun w hw => ?_
      rcases hmem w hw with e | e | e | e
      · exact absurd (e ▸ hw) hsv
      · simp [e]
      · exact absurd (e ▸ hw) hdv
      · simp [e]
  · have hdeg := h.gr.deg v (hvd ▸ dS)
    obtain ⟨w, hw, hwz⟩ := Finset.exists_mem_ne (s := N v) (by omega) z
    exact ⟨w, hw, Or.inr (pre_step hv hw (Or.inr hvd) (Or.inl (h.Nd w (hvd ▸ hw))) hwz)⟩

theorem cut (h : Shape S N s t a b d a3 b3 R) (T : Set V) (z : V) (hT : T ⊆ R) (hz : z ∈ R ∨ z = d)
    (hcut : ∀ x ∈ T, x ∉ Pre N d a3 R z)
    (x : V) (hxT : x ∈ T) (hxz : x ≠ z) (K : Set V) (hKT : K ⊆ T) (hK : ∀ v ∈ K, ∃ w ∈ N v, w ∈ K)
    (hx : s ∈ N x ∨ x ∈ K)
    (hbad : ∀ v ∈ Pre N d a3 R z, s ∈ N v → b ∈ N v → ∃ w ∈ N v, w ∈ R ∧ w ≠ z) : False := by
  obtain ⟨aS, bS, dS, sa, sb, ta, td, ab, ad⟩ := h.facts
  have hgo := h.cut_path z x hz (hT hxT) hxz (hcut x hxT)
  have KPre : ∀ v ∈ K, v ∉ Pre N d a3 R z := fun v hv => hcut v (hKT hv)
  refine h.split_false ({s, b} ∪ On (A N d R) {w | w ∈ R ∧ w ≠ z ∧ w ∉ Pre N d a3 R z} b3 x ∪ K) ({t, a} ∪ Pre N d a3 R z) (Or.inl (Or.inl (Or.inl rfl)))
    (Or.inl (Or.inl rfl)) ?_ ?_ ?_ ?_ (h.pre_closed z hbad)
  · rintro v (((e | e) | hv) | hv)
    · exact e ▸ h.sS
    · exact (Set.mem_singleton_iff.1 e) ▸ bS
    · exact h.RS (On.sub hv).1
    · exact h.RS (hT (hKT hv))
  · rintro v ((e | e) | hv)
    · exact e ▸ h.tS
    · exact (Set.mem_singleton_iff.1 e) ▸ aS
    · exact (h.pre_rd hv).elim h.RS (fun e => e ▸ dS)
  · rintro v (((e | e) | hv) | hv) ((e' | e') | hv')
    · exact h.st (e.symm.trans e')
    · exact sa (e.symm.trans e')
    · exact (h.pre_rd hv').elim (fun hR => h.sR (e ▸ hR)) (fun e' => h.sd (e.symm.trans e'))
    · exact h.tb (e'.symm.trans e)
    · exact ab (Eq.trans (Eq.symm e') e)
    · exact (h.pre_rd hv').elim (fun hR => h.bR (e ▸ hR)) (fun e' => h.bd (Eq.trans (Eq.symm e) e'))
    · exact h.tR (e' ▸ (On.sub hv).1)
    · exact h.aR (e' ▸ (On.sub hv).1)
    · exact (On.sub hv).2.2 hv'
    · exact h.tR (e' ▸ hT (hKT hv))
    · exact h.aR (e' ▸ hT (hKT hv))
    · exact KPre v hv hv'
  · rintro v (((e | e) | hv) | hv)
    · exact ⟨b, by rw [e]; simp [h.Ns], Or.inl (Or.inl (Or.inr rfl))⟩
    · exact ⟨b3, by rw [Set.mem_singleton_iff.1 e]; simp [h.Nb], Or.inl (Or.inr (On.start hgo))⟩
    · rcases On.next hv with e | ⟨c, hc, hcO⟩
      · rcases hx with hs | hk
        · exact ⟨s, e ▸ hs, Or.inl (Or.inl (Or.inl rfl))⟩
        · obtain ⟨w, hw, hwK⟩ := hK x hk
          exact ⟨w, e ▸ hw, Or.inr hwK⟩
      · exact ⟨c, hc.1, Or.inl (Or.inr hcO)⟩
    · obtain ⟨w, hw, hwK⟩ := hK v hv
      exact ⟨w, hw, Or.inr hwK⟩

theorem dRS (h : Shape S N s t a b d a3 b3 R) {v : V} (hv : v ∈ R ∨ v = d) : v ∈ S :=
  hv.elim h.RS (fun e => e ▸ h.facts.2.2.1)

theorem off (h : Shape S N s t a b d a3 b3 R) {v : V} (hv : v ∈ R ∨ v = d) : v ≠ s ∧ v ≠ t ∧ v ≠ a ∧ v ≠ b := by
  obtain ⟨aS, bS, dS, sa, sb, ta, td, ab, ad⟩ := h.facts
  rcases hv with hv | rfl
  · obtain ⟨-, h1, h2, h3, h4, -⟩ := (h.Rdef v).1 hv
    exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h.sd.symm, td.symm, ad.symm, h.bd.symm⟩

theorem go1 (h : Shape S N s t a b d a3 b3 R) (P Q : Set V) (hP : ∀ v ∈ P, v ∈ R ∨ v = d) (hQ : ∀ v ∈ Q, v ∈ R ∨ v = d)
    (hPQ : ∀ v ∈ P, v ∉ Q) (ha : a3 ∈ P) (hd : d ∈ Q) (cP : ∀ v ∈ P, (∃ w ∈ N v, w ∈ P) ∨ s ∈ N v)
    (cQ : ∀ v ∈ Q, (∃ w ∈ N v, w ∈ Q) ∨ b ∈ N v) : False := by
  obtain ⟨aS, bS, dS, sa, sb, ta, td, ab, ad⟩ := h.facts
  refine h.split_false ({s, a} ∪ P) ({t, b} ∪ Q) (Or.inl (Or.inl rfl)) (Or.inl (Or.inl rfl)) ?_ ?_ ?_ ?_ ?_
  · rintro v ((e | e) | hv)
    · exact e ▸ h.sS
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_4
    · exact (Set.mem_singleton_iff.1 e) ▸ aS
    · exact h.dRS (hP v hv)
  · rintro v ((e | e) | hv)
    · exact e ▸ h.tS
    · exact (Set.mem_singleton_iff.1 e) ▸ bS
    · exact h.dRS (hQ v hv)
  · rintro v ((e | e) | hv) ((e' | e') | hv')
    · exact h.st (Eq.trans (Eq.symm e) e')
    · exact sb (Eq.trans (Eq.symm e) e')
    · exact (h.off (hQ v hv')).1 e
    · exact ta (Eq.trans (Eq.symm e') e)
    · exact ab (Eq.trans (Eq.symm e) e')
    · exact (h.off (hQ v hv')).2.2.1 e
    · exact (h.off (hP v hv)).2.1 e'
    · exact (h.off (hP v hv)).2.2.2 e'
    · exact hPQ v hv hv'
  · rintro v ((e | e) | hv)
    · exact ⟨a, by rw [e]; simp [h.Ns], Or.inl (Or.inr rfl)⟩
    · exact ⟨a3, by rw [Set.mem_singleton_iff.1 e]; simp [h.Na], Or.inr ha⟩
    · rcases cP v hv with ⟨w, hw, hwP⟩ | hs
      · exact ⟨w, hw, Or.inr hwP⟩
      · exact ⟨s, hs, Or.inl (Or.inl rfl)⟩
  · rintro v ((e | e) | hv)
    · exact ⟨d, by rw [e]; simp [h.Nt], Or.inr hd⟩
    · exact ⟨d, by rw [Set.mem_singleton_iff.1 e]; simp [h.Nb], Or.inr hd⟩
    · rcases cQ v hv with ⟨w, hw, hwQ⟩ | hb
      · exact ⟨w, hw, Or.inr hwQ⟩
      · exact ⟨b, hb, Or.inl (Or.inr rfl)⟩

private theorem wm__gh_jkivilin_36545d7c_4 : True := trivial

theorem go2 (h : Shape S N s t a b d a3 b3 R) (P Q : Set V) (hP : ∀ v ∈ P, v ∈ R ∨ v = d) (hQ : ∀ v ∈ Q, v ∈ R ∨ v = d)
    (hPQ : ∀ v ∈ P, v ∉ Q) (ha : a3 ∈ P) (hd : d ∈ Q) (cP : ∀ v ∈ P, (∃ w ∈ N v, w ∈ P) ∨ a ∈ N v)
    (cQ : ∀ v ∈ Q, (∃ w ∈ N v, w ∈ Q) ∨ s ∈ N v) : False := by
  obtain ⟨aS, bS, dS, sa, sb, ta, td, ab, ad⟩ := h.facts
  refine h.split_false ({s, b} ∪ Q) ({t, a} ∪ P) (Or.inl (Or.inl rfl)) (Or.inl (Or.inl rfl)) ?_ ?_ ?_ ?_ ?_
  · rintro v ((e | e) | hv)
    · exact e ▸ h.sS
    · exact (Set.mem_singleton_iff.1 e) ▸ bS
    · exact h.dRS (hQ v hv)
  · rintro v ((e | e) | hv)
    · exact e ▸ h.tS
    · exact (Set.mem_singleton_iff.1 e) ▸ aS
    · exact h.dRS (hP v hv)
  · rintro v ((e | e) | hv) ((e' | e') | hv')
    · exact h.st (Eq.trans (Eq.symm e) e')
    · exact sa (Eq.trans (Eq.symm e) e')
    · exact (h.off (hP v hv')).1 e
    · exact h.tb (Eq.trans (Eq.symm e') e)
    · exact ab (Eq.trans (Eq.symm e') e)
    · exact (h.off (hP v hv')).2.2.2 e
    · exact (h.off (hQ v hv)).2.1 e'
    · exact (h.off (hQ v hv)).2.2.1 e'
    · exact hPQ v hv' hv
  · rintro v ((e | e) | hv)
    · exact ⟨b, by rw [e]; simp [h.Ns], Or.inl (Or.inr rfl)⟩
    · exact ⟨d, by rw [Set.mem_singleton_iff.1 e]; simp [h.Nb], Or.inr hd⟩
    · rcases cQ v hv with ⟨w, hw, hwQ⟩ | hs
      · exact ⟨w, hw, Or.inr hwQ⟩
      · exact ⟨s, hs, Or.inl (Or.inl rfl)⟩
  · rintro v ((e | e) | hv)
    · exact ⟨a, by rw [e]; simp [h.Nt], Or.inl (Or.inr rfl)⟩
    · exact ⟨a3, by rw [Set.mem_singleton_iff.1 e]; simp [h.Na], Or.inr ha⟩
    · rcases cP v hv with ⟨w, hw, hwP⟩ | hb
      · exact ⟨w, hw, Or.inr hwP⟩
      · exact ⟨a, hb, Or.inl (Or.inr rfl)⟩

omit [DecidableEq V] in
theorem go_rd {X : Set V} {p m : V} (hp : p ∈ R ∨ p = d) (hg : Go (A N d R) X p m) : m ∈ R ∨ m = d := by
  rcases Relation.ReflTransGen.cases_tail hg.2 with e | ⟨c, -, hc⟩
  · exact e ▸ hp
  · exact hc.1.2.2

theorem src (h : Shape S N s t a b d a3 b3 R) {p : V} (hp : p = a3 ∨ p = d) : p ∈ R ∨ p = d :=
  hp.imp (fun e => by rw [e]; exact h.a3R) id

theorem a3d (h : Shape S N s t a b d a3 b3 R) : a3 ≠ d := fun e => h.dR (e ▸ h.a3R)

theorem link_or_cut (h : Shape S N s t a b d a3 b3 R) (T : Set V) (hT : T ⊆ R) (hne : T.Nonempty) :
    (∃ X Y : Set V, (∀ v ∈ X, v ∉ Y) ∧ (∃ e ∈ T, Go (A N d R) X a3 e) ∧ ∃ e ∈ T, Go (A N d R) Y d e) ∨
    ∃ z, (z ∈ R ∨ z = d) ∧ ∀ x ∈ T, x ∉ Pre N d a3 R z := by
  have : Nonempty V := ⟨s⟩
  by_cases H : ∀ z : V, ∃ p ∈ ({a3, d} : Set V), ∃ e ∈ T, Go (A N d R) {w | w ≠ z} p e
  · left
    obtain ⟨X, Y, hd, ⟨p, hp, e, he, g⟩, ⟨p', hp', e', he', g'⟩⟩ :=
      menger_rel S (A N d R) (fun u v huv => ⟨h.dRS huv.2.1, h.dRS huv.2.2⟩) {a3, d} T H
    rw [Set.disjoint_left] at hd
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · exact absurd (hp' ▸ g'.1) (hd (hp ▸ g.1))
    · exact ⟨X, Y, fun v => @hd v, ⟨e, he, hp ▸ g⟩, ⟨e', he', (Set.mem_singleton_iff.1 hp') ▸ g'⟩⟩
    · exact ⟨Y, X, fun v hv hv' => hd hv' hv, ⟨e', he', hp' ▸ g'⟩, ⟨e, he, (Set.mem_singleton_iff.1 hp) ▸ g⟩⟩
    · exact absurd ((Set.mem_singleton_iff.1 hp') ▸ g'.1) (hd ((Set.mem_singleton_iff.1 hp) ▸ g.1))
  · right
    push Not at H
    obtain ⟨z, hz⟩ := H
    refine ⟨z, ?_, ?_⟩
    · by_contra hzn
      obtain ⟨x, hx⟩ := hne
      obtain ⟨p, hp, -, hg⟩ := h.reach x (hT hx)
      refine hz p hp x hx ⟨fun e => hzn (e ▸ h.src hp), ?_⟩
      exact Relation.ReflTransGen.mono (fun u v huv => ⟨huv.1, fun e => hzn (e ▸ huv.1.2.2)⟩) _ _ hg
    · rintro x hx ⟨p, hp, hg⟩
      exact hz p hp x hx hg

theorem s_R (h : Shape S N s t a b d a3 b3 R) {v : V} (hv : v ∈ R ∨ v = d) (hs : s ∈ N v) : v ∈ R := by
  rcases hv with hv | rfl
  · exact hv
  · exact absurd (h.Nd s hs) h.sR

theorem U_unique (h : Shape S N s t a b d a3 b3 R) (x y : V) (hx : x ∈ R) (hy : y ∈ R) (sx : s ∈ N x) (sy : s ∈ N y)
    (ux : b ∈ N x ∨ d ∈ N x) (uy : b ∈ N y ∨ d ∈ N y) : x = y := by
  by_contra hxy
  let U : Set V := {r | r ∈ R ∧ s ∈ N r ∧ (b ∈ N r ∨ d ∈ N r)}
  rcases h.link_or_cut U (fun r hr => hr.1) ⟨x, hx, sx, ux⟩ with ⟨X, Y, hd, ⟨e, he, g⟩, ⟨e', he', g'⟩⟩ | ⟨z, hz, hcut⟩
  · refine h.go1 (On (A N d R) X a3 e) (On (A N d R) Y d e') (fun v hv => go_rd (Or.inl h.a3R) hv.1)
      (fun v hv => go_rd (Or.inr rfl) hv.1) (fun v hv hv' => hd v (On.sub hv) (On.sub hv')) (On.start g) (On.start g') ?_ ?_
    · intro v hv
      rcases On.next hv with rfl | ⟨c, hc, hcO⟩
      · exact Or.inr he.2.1
      · exact Or.inl ⟨c, hc.1, hcO⟩
    · intro v hv
      rcases On.next hv with rfl | ⟨c, hc, hcO⟩
      · rcases he'.2.2 with hb | hd'
        · exact Or.inr hb
        · exact Or.inl ⟨d, hd', On.start g'⟩
      · exact Or.inl ⟨c, hc.1, hcO⟩
  · have bad : ∀ v ∈ Pre N d a3 R z, s ∈ N v → b ∈ N v → ∃ w ∈ N v, w ∈ R ∧ w ≠ z := fun v hv hs hb =>
      absurd hv (hcut v ⟨h.s_R (h.pre_rd hv) hs, hs, Or.inl hb⟩)
    by_cases e : x = z
    · exact h.cut U z (fun r hr => hr.1) hz hcut y ⟨hy, sy, uy⟩ (fun e' => hxy (e.trans e'.symm)) ∅ (Set.empty_subset _)
        (fun _ hv => absurd hv (Set.notMem_empty _)) (Or.inl sy) bad
    · exact h.cut U z (fun r hr => hr.1) hz hcut x ⟨hx, sx, ux⟩ e ∅ (Set.empty_subset _)
        (fun _ hv => absurd hv (Set.notMem_empty _)) (Or.inl sx) bad

theorem linked (h : Shape S N s t a b d a3 b3 R) :
    ∃ X Y : Set V, (∀ v ∈ X, v ∉ Y) ∧ (∃ e, e ∈ R ∧ s ∈ N e ∧ Go (A N d R) X a3 e) ∧ ∃ e, e ∈ R ∧ s ∈ N e ∧ Go (A N d R) Y d e := by
  obtain ⟨x, hx, y, hy, hxy, sx, sy⟩ := h.two
  let T : Set V := {r | r ∈ R ∧ s ∈ N r}
  rcases h.link_or_cut T (fun r hr => hr.1) ⟨x, hx, sx⟩ with ⟨X, Y, hd, ⟨e, he, g⟩, ⟨e', he', g'⟩⟩ | ⟨z, hz, hcut⟩
  · exact ⟨X, Y, hd, ⟨e, he.1, he.2, g⟩, ⟨e', he'.1, he'.2, g'⟩⟩
  · exfalso
    have bad : ∀ v ∈ Pre N d a3 R z, s ∈ N v → b ∈ N v → ∃ w ∈ N v, w ∈ R ∧ w ≠ z := fun v hv hs _ =>
      absurd hv (hcut v ⟨h.s_R (h.pre_rd hv) hs, hs⟩)
    by_cases e : x = z
    · exact h.cut T z (fun r hr => hr.1) hz hcut y ⟨hy, sy⟩ (fun e' => hxy (e.trans e'.symm)) ∅ (Set.empty_subset _)
        (fun _ hv => absurd hv (Set.notMem_empty _)) (Or.inl sy) bad
    · exact h.cut T z (fun r hr => hr.1) hz hcut x ⟨hx, sx⟩ e ∅ (Set.empty_subset _)
        (fun _ hv => absurd hv (Set.notMem_empty _)) (Or.inl sx) bad

def Ac (N : V → Finset V) (d : V) (R K : Set V) (k u v : V) : Prop :=
  u ∉ K ∧ ((v ∉ K ∧ A N d R u v) ∨ (v = k ∧ ∃ q ∈ K, A N d R u q))

theorem K_cut (h : Shape S N s t a b d a3 b3 R) (K : Set V) (hKR : K ⊆ R) (k : V) (hk : k ∈ K) (hK : ∀ v ∈ K, ∃ w ∈ N v, w ∈ K)
    (x : V) (hxR : x ∈ R) (hxK : x ∉ K) (sx : s ∈ N x) (p0 : V) (hp0 : p0 = a3 ∨ p0 = d) (hg : Go (A N d R) Kᶜ p0 x) :
    ∃ z, (z ∈ R ∨ z = d) ∧ z ∉ K ∧ ∀ v ∈ K ∪ {x}, v ∉ Pre N d a3 R z := by
  classical
  have : Nonempty V := ⟨s⟩
  have dK : d ∉ K := fun hd => h.dR (hKR hd)
  have kR := hKR hk
  let f : V → V := fun p => if p ∈ K then k else p
  have fin : ∀ p, p ∈ K → f p = k := fun p hp => ite_eq_left hp
  have fout : ∀ p, p ∉ K → f p = p := fun p hp => ite_eq_right hp
  have frd : ∀ p, p = a3 ∨ p = d → f p ∈ R ∨ f p = d := by
    intro p hp
    by_cases hpK : p ∈ K
    · rw [fin p hpK]; exact Or.inl kR
    · rw [fout p hpK]; exact h.src hp
  have crd : ∀ u v, Ac N d R K k u v → (u ∈ R ∨ u = d) ∧ (v ∈ R ∨ v = d) := by
    rintro u v ⟨-, ⟨-, huv⟩ | ⟨rfl, q, -, huq⟩⟩
    · exact huv.2
    · exact ⟨huq.2.1, Or.inl kR⟩
  have grd : ∀ (X : Set V) (p m : V), (p = a3 ∨ p = d) → Go (Ac N d R K k) X (f p) m → m ∈ R ∨ m = d := by
    intro X p m hp hg
    rcases Relation.ReflTransGen.cases_tail hg.2 with e | ⟨c, -, hc⟩
    · exact e ▸ frd p hp
    · exact (crd _ _ hc.1).2
  have gK : ∀ (X : Set V) (p m : V), k ∉ X → Go (Ac N d R K k) X (f p) m → m ∉ K := by
    intro X p m hkX hg hm
    rcases Relation.ReflTransGen.cases_tail hg.2 with e | ⟨c, -, hc⟩
    · by_cases hpK : p ∈ K
      · exact hkX (fin p hpK ▸ hg.1)
      · exact hpK (by rw [fout p hpK] at e; exact e ▸ hm)
    · rcases hc.1.2 with ⟨hmK, -⟩ | ⟨hmk, -⟩
      · exact hmK hm
      · exact hkX (hmk ▸ hc.2)

  have toK : ∀ (X : Set V) (p : V), (p = a3 ∨ p = d) → Go (Ac N d R K k) X (f p) k →
      ∃ C : Set V, K ⊆ C ∧ p ∈ C ∧ (∀ v ∈ C, v ∈ R ∨ v = d) ∧ (∀ v ∈ C, v ∈ K ∨ v ∈ X) ∧ ∀ v ∈ C, ∃ w ∈ N v, w ∈ C := by
    intro X p hp hg
    refine ⟨K ∪ (On (Ac N d R K k) X (f p) k \ K), Set.subset_union_left, ?_, ?_, ?_, ?_⟩
    · by_cases hpK : p ∈ K
      · exact Or.inl hpK
      · refine Or.inr ⟨?_, hpK⟩
        have := On.start hg
        rw [fout p hpK] at this ⊢; exact this
    · rintro v (hv | hv)
      · exact Or.inl (hKR hv)
      · exact grd X p v hp hv.1.1
    · rintro v (hv | hv)
      · exact Or.inl hv
      · exact Or.inr (On.sub hv.1)
    · rintro v (hv | ⟨hv, hvK⟩)
      · obtain ⟨w, hw, hwK⟩ := hK v hv
        exact ⟨w, hw, Or.inl hwK⟩
      · rcases On.next hv with rfl | ⟨c, hc, hcO⟩
        · exact absurd hk hvK
        · rcases hc.2 with ⟨hcK, hvc⟩ | ⟨-, q, hq, hvq⟩
          · exact ⟨c, hvc.1, Or.inr ⟨hcO, hcK⟩⟩
          · exact ⟨q, hvq.1, Or.inl hq⟩

  have tox : ∀ (X : Set V) (p : V), (p = a3 ∨ p = d) → k ∉ X → Go (Ac N d R K k) X (f p) x →
      ∃ C : Set V, p ∈ C ∧ (∀ v ∈ C, v ∈ R ∨ v = d) ∧ (∀ v ∈ C, v ∉ K ∧ v ∈ X) ∧ ∀ v ∈ C, (∃ w ∈ N v, w ∈ C) ∨ s ∈ N v := by
    intro X p hp hkX hg
    refine ⟨On (Ac N d R K k) X (f p) x, ?_, fun v hv => grd X p v hp hv.1, fun v hv => ⟨gK X p v hkX hv.1, On.sub hv⟩, ?_⟩
    · have hpK : p ∉ K := fun hpK => hkX (fin p hpK ▸ hg.1)
      have := On.start hg
      rw [fout p hpK] at this ⊢; exact this
    · intro v hv
      rcases On.next hv with rfl | ⟨c, hc, hcO⟩
      · exact Or.inr sx
      · rcases hc.2 with ⟨-, hvc⟩ | ⟨hck, -⟩
        · exact Or.inl ⟨c, hvc.1, hcO⟩
        · exact absurd (hck ▸ On.sub hcO) hkX
  have fd : f d = d := fout d dK
  by_cases H : ∀ z : V, ∃ p ∈ ({f a3, f d} : Set V), ∃ e ∈ ({k, x} : Set V), Go (Ac N d R K k) {w | w ≠ z} p e
  · exfalso
    obtain ⟨X, Y, hd, ⟨p, hp, e, he, g⟩, ⟨p', hp', e', he', g'⟩⟩ :=
      menger_rel S (Ac N d R K k) (fun u v huv => ⟨h.dRS (crd u v huv).1, h.dRS (crd u v huv).2⟩) {f a3, f d} {k, x} H
    rw [Set.disjoint_left] at hd

    have main : ∀ (X Y : Set V), (∀ v ∈ X, v ∉ Y) → ∀ p p', (p = f a3 ∨ p = f d) → (p' = f a3 ∨ p' = f d) →
        Go (Ac N d R K k) X p k → Go (Ac N d R K k) Y p' x → False := by
      intro X Y hd p p' hp hp' g g'
      have hkY : k ∉ Y := hd k g.mem
      rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
      · exact hd _ g.1 g'.1
      · obtain ⟨C, hKC, hpC, hCrd, hCX, hCc⟩ := toK X a3 (Or.inl rfl) g
        obtain ⟨D, hpD, hDrd, hDY, hDc⟩ := tox Y d (Or.inr rfl) hkY g'
        exact h.go2 C D hCrd hDrd (fun v hv hv' => (hCX v hv).elim (hDY v hv').1 (fun hX => hd v hX (hDY v hv').2)) hpC hpD
          (fun v hv => Or.inl (hCc v hv)) hDc
      · obtain ⟨C, hKC, hpC, hCrd, hCX, hCc⟩ := toK X d (Or.inr rfl) g
        obtain ⟨D, hpD, hDrd, hDY, hDc⟩ := tox Y a3 (Or.inl rfl) hkY g'
        exact h.go1 D C hDrd hCrd (fun v hv' hv => (hCX v hv).elim (hDY v hv').1 (fun hX => hd v hX (hDY v hv').2)) hpD hpC
          hDc (fun v hv => Or.inl (hCc v hv))
      · exact hd _ g.1 g'.1
    rcases he with he | he <;> rcases he' with he' | he'
    · exact hd (he ▸ g.mem) (he' ▸ g'.mem)
    · exact main X Y (fun v => @hd v) p p' hp hp' (he ▸ g) (Set.mem_singleton_iff.1 he' ▸ g')
    · exact main Y X (fun v hv hv' => hd hv' hv) p' p hp' hp (he' ▸ g') (Set.mem_singleton_iff.1 he ▸ g)
    · exact hd (Set.mem_singleton_iff.1 he ▸ g.mem) (Set.mem_singleton_iff.1 he' ▸ g'.mem)
  · push Not at H
    obtain ⟨z, hz⟩ := H
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_5
    have hp0K : p0 ∉ K := hg.1
    have fsrc : ∀ p, p = a3 ∨ p = d → f p ∈ ({f a3, f d} : Set V) := by
      rintro p (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl

    have avoid : (∀ v, v ∉ K → (v ∈ R ∨ v = d) → v ≠ z) → False := by
      intro hv
      refine hz (f p0) (fsrc p0 hp0) x (Or.inr rfl) ?_
      rw [fout p0 hp0K]
      refine ⟨hv p0 hp0K (h.src hp0), ?_⟩
      have : ∀ m, Relation.ReflTransGen (fun u v => A N d R u v ∧ v ∈ Kᶜ) p0 m → m ∉ K ∧
          Relation.ReflTransGen (fun u v => Ac N d R K k u v ∧ v ∈ {w | w ≠ z}) p0 m := by
        intro m hm
        induction hm with
        | refl => exact ⟨hp0K, .refl⟩
        | tail _ hc ih => exact ⟨hc.2, ih.2.tail ⟨⟨ih.1, Or.inl ⟨hc.2, hc.1⟩⟩, hv _ hc.2 hc.1.2.2⟩⟩
      exact (this x hg.2).2
    have zK : z ∉ K := fun hzK => avoid fun v hv _ e => hv (e ▸ hzK)
    have kz : k ≠ z := fun e => zK (e ▸ hk)
    refine ⟨z, ?_, zK, ?_⟩
    · by_contra hzn
      exact avoid fun v _ hv e => hzn (e ▸ hv)
    · rintro v hv ⟨p, hp, hgp⟩
      have conv : ∀ m, Go (A N d R) {w | w ≠ z} p m →
          Go (Ac N d R K k) {w | w ≠ z} (f p) k ∨ (m ∉ K ∧ Go (Ac N d R K k) {w | w ≠ z} (f p) m) := by
        rintro m ⟨hpz, hm⟩
        induction hm with
        | refl =>
          by_cases hpK : p ∈ K
          · left; rw [fin p hpK]; exact Go.refl kz
          · right; rw [fout p hpK]; exact ⟨hpK, Go.refl hpz⟩
        | tail _ hc ih =>
          rename_i m c _
          rcases ih with ih | ⟨hmK, ih⟩
          · exact Or.inl ih
          by_cases hcK : c ∈ K
          · exact Or.inl (ih.tail ⟨hmK, Or.inr ⟨rfl, c, hcK, hc.1⟩⟩ kz)
          · exact Or.inr ⟨hcK, ih.tail ⟨hmK, Or.inl ⟨hcK, hc.1⟩⟩ hc.2⟩
      rcases conv v hgp with hk' | ⟨hvK, hv'⟩
      · exact hz (f p) (fsrc p hp) k (Or.inl rfl) hk'
      · rcases hv with hv | hv
        · exact hvK hv
        · exact hz (f p) (fsrc p hp) x (Or.inr rfl) (Set.mem_singleton_iff.1 hv ▸ hv')

private theorem wm__gh_jkivilin_36545d7c_5 : True := trivial

theorem K_cuts_U (h : Shape S N s t a b d a3 b3 R) (K : Set V) (hKR : K ⊆ R) (hne : K.Nonempty) (hK : ∀ v ∈ K, ∃ w ∈ N v, w ∈ K)
    (x : V) (hxR : x ∈ R) (hxK : x ∉ K) (sx : s ∈ N x) (bx : b ∈ N x) (p0 : V) (hp0 : p0 = a3 ∨ p0 = d)
    (hg : Go (A N d R) Kᶜ p0 x) : False := by
  obtain ⟨k, hk⟩ := hne
  obtain ⟨z, hz, hzK, hcut⟩ := h.K_cut K hKR k hk hK x hxR hxK sx p0 hp0 hg
  refine h.cut (K ∪ {x}) z ?_ hz hcut k (Or.inl hk) (fun e => hzK (e ▸ hk)) K Set.subset_union_left hK (Or.inr hk) ?_
  · rintro v (hv | hv)
    · exact hKR hv
    · exact Set.mem_singleton_iff.1 hv ▸ hxR
  · intro v hv hs hb
    have := h.U_unique v x (h.s_R (h.pre_rd hv) hs) hxR hs sx (Or.inl hb) (Or.inl bx)
    exact absurd hv (hcut v (Or.inr this))

theorem K_cuts (h : Shape S N s t a b d a3 b3 R) (K : Set V) (hKR : K ⊆ R) (hne : K.Nonempty) (hK : ∀ v ∈ K, ∃ w ∈ N v, w ∈ K)
    (x : V) (hxR : x ∈ R) (hxK : x ∉ K) (sx : s ∈ N x) (p0 : V) (hp0 : p0 = a3 ∨ p0 = d) (hg : Go (A N d R) Kᶜ p0 x) : False := by
  obtain ⟨k, hk⟩ := hne
  obtain ⟨z, hz, hzK, hcut⟩ := h.K_cut K hKR k hk hK x hxR hxK sx p0 hp0 hg
  by_cases hbad : ∃ v ∈ Pre N d a3 R z, s ∈ N v ∧ b ∈ N v
  · obtain ⟨v, hv, hs, hb⟩ := hbad
    obtain ⟨p, hp, hpz, hgv⟩ := id hv
    refine h.K_cuts_U K hKR ⟨k, hk⟩ hK v (h.s_R (h.pre_rd hv) hs) (fun hvK => hcut v (Or.inl hvK) hv) hs hb p hp ?_
    have pre : ∀ m, Relation.ReflTransGen (fun u v => A N d R u v ∧ v ∈ {w | w ≠ z}) p m → m ∈ Pre N d a3 R z :=
      fun m hm => ⟨p, hp, hpz, hm⟩
    refine ⟨fun hpK => hcut p (Or.inl hpK) (pre p .refl), ?_⟩
    have : ∀ m, Relation.ReflTransGen (fun u v => A N d R u v ∧ v ∈ {w | w ≠ z}) p m →
        Relation.ReflTransGen (fun u v => A N d R u v ∧ v ∈ Kᶜ) p m := by
      intro m hm
      induction hm with
      | refl => exact .refl
      | tail hm hc ih => exact ih.tail ⟨hc.1, fun hcK => hcut _ (Or.inl hcK) (pre _ (hm.tail hc))⟩
    exact this v hgv
  · refine h.cut (K ∪ {x}) z ?_ hz hcut k (Or.inl hk) (fun e => hzK (e ▸ hk)) K Set.subset_union_left hK (Or.inr hk) ?_
    · rintro v (hv | hv)
      · exact hKR hv
      · exact Set.mem_singleton_iff.1 hv ▸ hxR
    · exact fun v hv hs hb => absurd ⟨v, hv, hs, hb⟩ hbad

theorem impossible (h : Shape S N s t a b d a3 b3 R) : False := by
  classical
  obtain ⟨aS, bS, dS, sa, sb, ta, td, ab, ad⟩ := h.facts
  obtain ⟨X, Y, hd, ⟨x, hxR, sx, g⟩, ⟨x', hx'R, sx', g'⟩⟩ := h.linked
  by_cases hal : ∃ c, Go (A N d R) X a3 c ∧ a ∈ N c
  · obtain ⟨c, gc, hc⟩ := hal
    refine h.go2 (On (A N d R) X a3 c) (On (A N d R) Y d x') (fun v hv => go_rd (Or.inl h.a3R) hv.1)
      (fun v hv => go_rd (Or.inr rfl) hv.1) (fun v hv hv' => hd v (On.sub hv) (On.sub hv')) (On.start gc) (On.start g') ?_ ?_
    · intro v hv
      rcases On.next hv with rfl | ⟨q, hq, hqO⟩
      · exact Or.inr hc
      · exact Or.inl ⟨q, hq.1, hqO⟩
    · intro v hv
      rcases On.next hv with rfl | ⟨q, hq, hqO⟩
      · exact Or.inr sx'
      · exact Or.inl ⟨q, hq.1, hqO⟩
  push Not at hal

  let Al : Finset V := S.filter fun r => r ∈ R ∧ a ∈ N r
  have mAl : ∀ r, r ∈ Al ↔ r ∈ R ∧ a ∈ N r := by
    intro r
    simp only [Al, Finset.mem_filter]
    exact ⟨fun hr => hr.2, fun hr => ⟨h.RS hr.1, hr⟩⟩
  have toR : ∀ w ∈ S, a ∈ N w → (∃ r ∈ R, r ∈ N w) → w ∈ R := by
    rintro w hwS haw ⟨r, hr, hrw⟩
    rcases h.inS hwS with e | e | e | e | e | e
    · rw [e, h.Ns] at hrw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrw
      rcases hrw with e | e | e
      · exact absurd (e ▸ hr) h.tR
      · exact absurd (e ▸ hr) h.aR
      · exact absurd (e ▸ hr) h.bR
    · rw [e, h.Nt] at hrw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrw
      rcases hrw with e | e | e
      · exact absurd (e ▸ hr) h.sR
      · exact absurd (e ▸ hr) h.aR
      · exact absurd (e ▸ hr) h.dR
    · exact absurd (e ▸ haw) (h.gr.loop a aS)
    · rw [e, h.Nb] at haw
      simp only [Finset.mem_insert, Finset.mem_singleton] at haw
      rcases haw with e | e | e
      · exact absurd e ad
      · exact absurd e ta.symm
      · exact absurd (e ▸ h.b3R) h.aR
    · exact absurd (h.Nd a (e ▸ haw)) h.aR
    · exact e
  have cov := cover S N h.gr h.ih s t h.sS h.tS h.st h.no
  have hne : Al.Nonempty := by
    obtain ⟨w, hwS, -, -, hwa, hw3⟩ := cov a a3 aS (by simp [h.Na]) (fun e => sa e.1.symm) (fun e => ta e.1.symm)
    exact ⟨w, (mAl w).2 ⟨toR w hwS hwa ⟨a3, h.a3R, hw3⟩, hwa⟩⟩
  obtain ⟨K, hKAl, hKne, hKc⟩ := exists_closed N Al hne (by
    intro r hr
    obtain ⟨hrR, har⟩ := (mAl r).1 hr
    obtain ⟨w, hwS, -, -, hwr, hwa⟩ := cov r a (h.RS hrR) har (fun e => h.sR (e.1 ▸ hrR)) (fun e => h.tR (e.1 ▸ hrR))
    exact ⟨w, (mAl w).2 ⟨toR w hwS hwa ⟨r, hrR, hwr⟩, hwa⟩, hwr⟩)
  have offK : ∀ m, Go (A N d R) X a3 m → m ∉ (K : Set V) := fun m hm hmK => hal m hm ((mAl m).1 (hKAl hmK)).2
  refine h.K_cuts (K : Set V) (fun r hr => ((mAl r).1 (hKAl hr)).1) hKne hKc x hxR (offK x g) sx a3 (Or.inl rfl)
    ⟨offK a3 (Go.refl g.1), ?_⟩
  obtain ⟨haX, hg⟩ := g
  have : ∀ m, Relation.ReflTransGen (fun u v => A N d R u v ∧ v ∈ X) a3 m →
      Relation.ReflTransGen (fun u v => A N d R u v ∧ v ∈ (K : Set V)ᶜ) a3 m := by
    intro m hm
    induction hm with
    | refl => exact .refl
    | tail hm hc ih => exact ih.tail ⟨hc.1, offK _ ⟨haX, hm.tail hc⟩⟩
  exact this x hg

end Shape
end TwoWalkers

namespace TwoWalkers

variable {V : Type*} [DecidableEq V]

structure Min (S : Finset V) (N : V → Finset V) (s t a b c d : V) : Prop where
  gr : Gr S N
  ih : ∀ (S' : Finset V) (N' : V → Finset V), S'.card < S.card → Gr S' N' →
    ∀ u ∈ S', ∀ v ∈ S', u ≠ v → Split S' N' u v
  no : ¬ Split S N s t
  sS : s ∈ S
  tS : t ∈ S
  st : s ≠ t
  deg3 : ∀ v ∈ S, (N v).card = 3
  Ns : N s = {t, a, b}
  Nt : N t = {s, c, d}

def Zs (S : Finset V) (s t : V) : Finset V := (S.erase s).erase t

def OrdArc (S : Finset V) (N : V → Finset V) (s t a b c d x y : V) : Prop :=
  x ∈ Zs S s t ∧ y ∈ Zs S s t ∧ y ∈ N x ∧ ¬ ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) ∧ ¬ ((x = c ∨ x = d) ∧ (y = c ∨ y = d))

inductive Cl (N : V → Finset V) (Z : Finset V) (X : Set V) : V → Prop
  | base {x : V} : x ∈ X → Cl N Z X x
  | step {v y y' : V} : v ∈ Z → y ∈ N v → y' ∈ N v → y ≠ y' → Cl N Z X y → Cl N Z X y' → Cl N Z X v

def TwoClosed (N : V → Finset V) (Z : Finset V) (B : Set V) : Prop :=
  B ⊆ Z ∧ ∀ v ∈ Z, ∀ y ∈ N v, ∀ y' ∈ N v, y ≠ y' → y ∈ B → y' ∈ B → v ∈ B

structure IsB (S : Finset V) (N : V → Finset V) (s t a b c d : V) (B : Set V) : Prop where
  closed2 : TwoClosed N (Zs S s t) B
  arc : ∃ x y, x ∈ B ∧ y ∈ B ∧ OrdArc S N s t a b c d x y
  special : a ∈ B ∧ b ∈ B ∧ c ∈ B ∧ d ∈ B
  gen : ∀ x y, x ∈ B → y ∈ B → OrdArc S N s t a b c d x y → ∀ v ∈ B, Cl N (Zs S s t) {x, y} v

def CaseN (S : Finset V) (N : V → Finset V) (s t a b c d : V) : Prop :=
  (∀ v ∈ Zs S s t, ∃ y ∈ N v, ∃ y' ∈ N v, y ≠ y' ∧ y ∈ Zs S s t ∧ y' ∈ Zs S s t) ∧
  ∀ x y, OrdArc S N s t a b c d x y → ∀ v ∈ Zs S s t, Cl N (Zs S s t) {x, y} v

def CaseE (S : Finset V) (N : V → Finset V) (s t a b c d : V) (B : Set V) : Prop :=
  ∃ w0 ∈ B, ∀ x y, x ∈ B → y ∈ B → OrdArc S N s t a b c d x y → x = w0 ∨ y = w0

theorem Cl.two {N : V → Finset V} {Z : Finset V} {X : Set V} {v : V} (h : Cl N Z X v) (hv : v ∉ X) :
    ∃ y ∈ N v, ∃ y' ∈ N v, y ≠ y' ∧ Cl N Z X y ∧ Cl N Z X y' := by
  cases h with
  | base hx => exact absurd hx hv
  | step _ hy hy' hne hc hc' => exact ⟨_, hy, _, hy', hne, hc, hc'⟩

theorem Cl.inside {N : V → Finset V} {Z : Finset V} {X B : Set V} (hB : TwoClosed N Z B) (hX : X ⊆ B) {v : V}
    (h : Cl N Z X v) : v ∈ B := by
  induction h with
  | base hx => exact hX hx
  | step hv hy hy' hne _ _ ih ih' => exact hB.2 _ hv _ hy _ hy' hne ih ih'

theorem Min.Zmem {S : Finset V} {N : V → Finset V} {s t a b c d : V} (_h : Min S N s t a b c d) {v : V} :
    v ∈ Zs S s t ↔ v ≠ t ∧ v ≠ s ∧ v ∈ S := by
  simp [Zs, Finset.mem_erase]

theorem Min.set_rule {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (Q : Set V) (hQ : Q ⊆ Zs S s t) (hne : Q.Nonempty) (hc : ∀ v ∈ Q, ∃ w ∈ N v, w ∈ Q) :
    ∃ v ∈ S, v ∉ Q ∧ ∃ x y, x ≠ y ∧ x ∈ N v ∧ y ∈ N v ∧ x ∈ Q ∧ y ∈ Q := by
  classical
  by_contra hcon
  have hat : ∀ v ∈ S, v ∉ Q → ∀ x ∈ N v, ∀ y ∈ N v, x ∈ Q → y ∈ Q → x = y := by
    intro v hv hvQ x hx y hy hxQ hyQ
    by_contra hxy
    exact hcon ⟨v, hv, hvQ, x, y, hxy, hx, hy, hxQ, hyQ⟩
  obtain ⟨q0, hq0⟩ := hne
  have hQS : ∀ v ∈ Q, v ∈ S := fun v hv => (h.Zmem.1 (hQ hv)).2.2
  have hsQ : s ∉ Q := fun hs => (h.Zmem.1 (hQ hs)).2.1 rfl
  have htQ : t ∉ Q := fun ht => (h.Zmem.1 (hQ ht)).1 rfl

  have h3 : ({t, a, b} : Finset V).card = 3 := by rw [← h.Ns]; exact h.deg3 s h.sS
  have hab : a ≠ b := by
    rintro rfl
    have : ({t, a, a} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le t ({a} : Finset V)
    omega
  have hta : t ≠ a := by
    rintro rfl
    have : ({t, t, b} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le t ({b} : Finset V)
    omega
  have htb : t ≠ b := by
    rintro rfl
    have : ({t, a, t} : Finset V).card ≤ 2 := by
      rw [show ({t, a, t} : Finset V) = {a, t} by ext x; simp <;> tauto]
      exact (Finset.card_insert_le a ({t} : Finset V)).trans (by simp)
    omega
  have haN : a ∈ N s := by rw [h.Ns]; simp
  have hbN : b ∈ N s := by rw [h.Ns]; simp
  obtain ⟨e, heN, heQ, het⟩ : ∃ e ∈ N s, e ∉ Q ∧ e ≠ t := by
    by_cases haQ : a ∈ Q
    · refine ⟨b, hbN, fun hbQ => hab (hat s h.sS hsQ a haN b hbN haQ hbQ), fun e => htb e.symm⟩
    · exact ⟨a, haN, haQ, fun e => hta e.symm⟩
  have heS : e ∈ S := h.gr.sub s h.sS heN
  have hes : e ≠ s := fun e' => h.gr.loop s h.sS (e' ▸ heN)
  let f : V → V := fun w => if w ∈ Q then q0 else w
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_6
  let S' : Finset V := S.filter (fun v => v ∉ Q ∨ v = q0)
  let N' : V → Finset V := fun v => if v = q0 then {s, t, e} else (N v).image f
  have hS' : ∀ v, v ∈ S' ↔ v ∈ S ∧ (v ∉ Q ∨ v = q0) := fun v => by simp [S']
  have hq0S' : q0 ∈ S' := (hS' q0).2 ⟨hQS q0 hq0, Or.inr rfl⟩
  have hfS' : ∀ w ∈ S, f w ∈ S' := by
    intro w hw
    by_cases hwQ : w ∈ Q
    · simp only [f, if_pos hwQ]; exact hq0S'
    · simp only [f, if_neg hwQ]; exact (hS' w).2 ⟨hw, Or.inl hwQ⟩
  have hG' : Gr S' N' := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv w hw
      by_cases hvq : v = q0
      · simp only [N', if_pos hvq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact (hS' _).2 ⟨h.sS, Or.inl hsQ⟩
        · exact (hS' _).2 ⟨h.tS, Or.inl htQ⟩
        · exact (hS' _).2 ⟨heS, Or.inl heQ⟩
      · simp only [N', if_neg hvq, Finset.mem_image] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        exact hfS' u (h.gr.sub v ((hS' v).1 hv).1 hu)
    · intro v hv hw
      by_cases hvq : v = q0
      · simp only [N', if_pos hvq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with e1 | e1 | e1
        · exact hsQ (e1 ▸ hvq ▸ hq0)
        · exact htQ (e1 ▸ hvq ▸ hq0)
        · exact heQ (e1 ▸ hvq ▸ hq0)
      · simp only [N', if_neg hvq, Finset.mem_image] at hw
        obtain ⟨u, hu, hfu⟩ := hw
        by_cases huQ : u ∈ Q
        · simp only [f, if_pos huQ] at hfu; exact hvq hfu.symm
        · simp only [f, if_neg huQ] at hfu
          exact h.gr.loop v ((hS' v).1 hv).1 (hfu ▸ hu)
    · intro v hv
      by_cases hvq : v = q0
      · simp only [N', if_pos hvq]
        have : ({s, t, e} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using fun e' : t = e => het e'.symm
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h.st, fun e' => hes e'.symm⟩
        omega
      · simp only [N', if_neg hvq]
        have hvS := ((hS' v).1 hv).1
        have hvQ : v ∉ Q := ((hS' v).1 hv).2.resolve_right hvq
        rw [Finset.card_image_of_injOn]
        · exact (h.deg3 v hvS).ge
        · intro x hx y hy hxy
          simp only [Finset.mem_coe] at hx hy
          by_cases hxQ : x ∈ Q <;> by_cases hyQ : y ∈ Q
          · exact hat v hvS hvQ x hx y hy hxQ hyQ
          · simp only [f, if_pos hxQ, if_neg hyQ] at hxy; exact absurd (hxy ▸ hq0) hyQ
          · simp only [f, if_neg hxQ, if_pos hyQ] at hxy; exact absurd (hxy.symm ▸ hq0) hxQ
          · simpa only [f, if_neg hxQ, if_neg hyQ] using hxy
  have hlt : S'.card < S.card := by
    obtain ⟨w, hw, hwQ⟩ := hc q0 hq0
    have hwq : w ≠ q0 := fun e' => h.gr.loop q0 (hQS q0 hq0) (e' ▸ hw)
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    exact ((hS' w).1 (hsub (hQS w hwQ))).2.elim (fun h' => h' hwQ) hwq
  obtain ⟨A, B, hsA, htB, hAS, hBS, hdAB, cA, cB⟩ :=
    h.ih S' N' hlt hG' s ((hS' s).2 ⟨h.sS, Or.inl hsQ⟩) t ((hS' t).2 ⟨h.tS, Or.inl htQ⟩) h.st

  have lift1 : ∀ C : Set V, C ⊆ S' → (∀ v ∈ C, ∃ w ∈ N' v, w ∈ C) →
      ∀ v ∈ C ∪ {u | q0 ∈ C ∧ u ∈ Q}, ∃ w ∈ N v, w ∈ C ∪ {u | q0 ∈ C ∧ u ∈ Q} := by
    intro C hCS cC v hv
    by_cases hvQ : v ∈ Q
    · have hq0C : q0 ∈ C := by
        rcases hv with hv | hv
        · rcases ((hS' v).1 (hCS hv)).2 with h' | h'
          · exact absurd hvQ h'
          · exact h' ▸ hv
        · exact hv.1
      obtain ⟨w, hw, hwQ⟩ := hc v hvQ
      exact ⟨w, hw, Or.inr ⟨hq0C, hwQ⟩⟩
    · have hvC : v ∈ C := hv.resolve_right (fun h' => hvQ h'.2)
      have hvq : v ≠ q0 := fun e' => hvQ (e' ▸ hq0)
      obtain ⟨w', hw', hw'C⟩ := cC v hvC
      simp only [N', if_neg hvq, Finset.mem_image] at hw'
      obtain ⟨u, hu, rfl⟩ := hw'
      by_cases huQ : u ∈ Q
      · simp only [f, if_pos huQ] at hw'C
        exact ⟨u, hu, Or.inr ⟨hw'C, huQ⟩⟩
      · simp only [f, if_neg huQ] at hw'C
        exact ⟨u, hu, Or.inl hw'C⟩
  apply h.no
  refine ⟨A ∪ {u | q0 ∈ A ∧ u ∈ Q}, B ∪ {u | q0 ∈ B ∧ u ∈ Q}, Or.inl hsA, Or.inl htB, ?_, ?_, ?_,
    lift1 A hAS cA, lift1 B hBS cB⟩
  · rintro v (hv | hv)
    · exact ((hS' v).1 (hAS hv)).1
    · exact hQS v hv.2
  · rintro v (hv | hv)
    · exact ((hS' v).1 (hBS hv)).1
    · exact hQS v hv.2
  · rw [Set.disjoint_left] at hdAB ⊢
    have hCQ : ∀ C : Set V, C ⊆ S' → ∀ v ∈ C, v ∈ Q → v = q0 := fun C hCS v hv hvQ =>
      ((hS' v).1 (hCS hv)).2.resolve_left (fun h' => h' hvQ)
    rintro v (hv | hv) (hw | hw)
    · exact hdAB hv hw
    · exact hdAB (hCQ A hAS v hv hw.2 ▸ hv) hw.1
    · exact hdAB hv.1 (hCQ B hBS v hw hv.2 ▸ hw)
    · exact hdAB hv.1 hw.1

private theorem wm__gh_jkivilin_36545d7c_6 : True := trivial

theorem lemmaQ_half {S : Finset V} {N : V → Finset V} {s t c d : V} (hG : Gr S N)
    (hsS : s ∈ S) (htS : t ∈ S) (hst : s ≠ t) (hno : ¬ Split S N s t)
    (hNt : N t = {s, c, d}) (hdeg : ∀ v ∈ S, (N v).card = 3)
    (Y : Set V) (hYZ : ∀ v ∈ Y, v ≠ s ∧ v ≠ t ∧ v ∈ S)
    (hYc : ∀ v ∈ Y, ∃ w ∈ N v, w ∈ Y)
    (hY2 : ∀ v ∈ S, v ≠ s → v ≠ t → ∀ y ∈ N v, ∀ y' ∈ N v, y ≠ y' → y ∈ Y → y' ∈ Y → v ∈ Y)
    (hsY : ∃ w ∈ N s, w ∈ Y) : c ∈ Y ∧ d ∈ Y := by
  classical
  have hsY' : s ∉ Y := fun h => (hYZ s h).1 rfl
  have htY : t ∉ Y := fun h => (hYZ t h).2.1 rfl
  have key : ∀ e, e ∈ N t → e ≠ s → e ∉ Y → False := by
    intro e het hes heY
    apply hno
    have heS : e ∈ S := hG.sub t htS het
    have het' : e ≠ t := fun h => hG.loop t htS (h ▸ het)
    let R : Set V := {v | v ∈ S ∧ v ≠ s ∧ v ≠ t ∧ v ∉ Y}
    refine ⟨insert s Y, insert t R, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro v (rfl | hv)
      · exact hsS
      · exact (hYZ v hv).2.2
    · rintro v (rfl | hv)
      · exact htS
      · exact hv.1
    · rw [Set.disjoint_left]
      rintro v (rfl | hv) (h | h)
      · exact hst h
      · exact h.2.1 rfl
      · exact htY (h ▸ hv)
      · exact h.2.2.2 hv
    · rintro v (rfl | hv)
      · obtain ⟨w, hw, hwY⟩ := hsY
        exact ⟨w, hw, Or.inr hwY⟩
      · obtain ⟨w, hw, hwY⟩ := hYc v hv
        exact ⟨w, hw, Or.inr hwY⟩
    · rintro v (rfl | hv)
      · exact ⟨e, het, Or.inr ⟨heS, hes, het', heY⟩⟩
      · have hvS : v ∈ S := hv.1
        by_contra hcon
        have hall : ∀ w ∈ N v, w = s ∨ w ∈ Y := by
          intro w hw
          by_contra h
          rw [not_or] at h
          apply hcon
          have hwS : w ∈ S := hG.sub v hvS hw
          by_cases hwt : w = t
          · exact ⟨w, hw, Or.inl hwt⟩
          · exact ⟨w, hw, Or.inr ⟨hwS, h.1, hwt, h.2⟩⟩
        have hsub : (N v).erase s ⊆ (N v).filter (fun w => w ∈ Y) := by
          intro w hw
          rw [Finset.mem_erase] at hw
          exact Finset.mem_filter.2 ⟨hw.2, (hall w hw.2).resolve_left hw.1⟩
        have hle : ((N v).filter (fun w => w ∈ Y)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          rw [Finset.mem_filter] at hx hy
          by_contra hxy
          exact hv.2.2.2 (hY2 v hvS hv.2.1 hv.2.2.1 x hx.1 y hy.1 hxy hx.2 hy.2)
        have h1 : ((N v).erase s).card ≤ 1 := (Finset.card_le_card hsub).trans hle
        have h2 : (N v).card ≤ ((N v).erase s).card + 1 := by
          by_cases hs : s ∈ N v
          · rw [← Finset.card_erase_add_one hs]
          · rw [Finset.erase_eq_of_notMem hs]; omega
        have := hdeg v hvS
        omega
  have hc : c ∈ N t := by rw [hNt]; simp
  have hd : d ∈ N t := by rw [hNt]; simp
  have hcs : c ≠ s := by
    intro e
    have h3 : ({s, c, d} : Finset V).card = 3 := by rw [← hNt]; exact hdeg t htS
    subst e
    have : ({c, c, d} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le c ({d} : Finset V)
    omega
  have hds : d ≠ s := by
    intro e
    have h3 : ({s, c, d} : Finset V).card = 3 := by rw [← hNt]; exact hdeg t htS
    subst e
    have : ({d, c, d} : Finset V).card ≤ 2 := by
      rw [show ({d, c, d} : Finset V) = {c, d} by ext x; simp <;> tauto]
      exact (Finset.card_insert_le c ({d} : Finset V)).trans (by simp)
    omega
  exact ⟨by_contra fun h => key c hc hcs h, by_contra fun h => key d hd hds h⟩

theorem Min.symm {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d) :
    Min S N t s c d a b :=
  ⟨h.gr, h.ih, fun hsp => h.no hsp.symm, h.tS, h.sS, h.st.symm, h.deg3, h.Nt, h.Ns⟩

theorem Min.cover {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    {x y : V} (hx : x ∈ S) (hy : y ∈ N x) (h1 : ¬ (x = s ∧ y = t)) (h2 : ¬ (x = t ∧ y = s)) :
    ∃ w ∈ S, w ≠ x ∧ w ≠ y ∧ x ∈ N w ∧ y ∈ N w :=
  TwoWalkers.cover S N h.gr h.ih s t h.sS h.tS h.st h.no x y hx hy h1 h2

theorem Min.lemmaQ {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (Q : Set V) (hQ : Q ⊆ Zs S s t) (hne : Q.Nonempty) (hc : ∀ v ∈ Q, ∃ w ∈ N v, w ∈ Q) :
    Cl N (Zs S s t) Q a ∧ Cl N (Zs S s t) Q b ∧ Cl N (Zs S s t) Q c ∧ Cl N (Zs S s t) Q d := by
  classical
  let Y : Set V := {v | Cl N (Zs S s t) Q v}
  have hYZ : Y ⊆ Zs S s t := by
    intro v hv
    induction hv with
    | base hx => exact hQ hx
    | step hv _ _ _ _ _ _ _ => exact hv
  have hYZ' : ∀ v ∈ Y, v ≠ s ∧ v ≠ t ∧ v ∈ S := fun v hv =>
    ⟨(h.Zmem.1 (hYZ hv)).2.1, (h.Zmem.1 (hYZ hv)).1, (h.Zmem.1 (hYZ hv)).2.2⟩
  have hYc : ∀ v ∈ Y, ∃ w ∈ N v, w ∈ Y := by
    intro v hv
    cases hv with
    | base hx =>
      obtain ⟨w, hw, hwX⟩ := hc _ hx
      exact ⟨w, hw, Cl.base hwX⟩
    | step _ hy _ _ hcy _ => exact ⟨_, hy, hcy⟩
  have hY2 : ∀ v ∈ S, v ≠ s → v ≠ t → ∀ y ∈ N v, ∀ y' ∈ N v, y ≠ y' → y ∈ Y → y' ∈ Y → v ∈ Y :=
    fun v hv hvs hvt y hy y' hy' hne' hyY hy'Y => Cl.step (h.Zmem.2 ⟨hvt, hvs, hv⟩) hy hy' hne' hyY hy'Y
  obtain ⟨q, hq⟩ := hne
  obtain ⟨v, hvS, hvY, x, y, hxy, hx, hy, hxY, hyY⟩ :=
    h.set_rule Y hYZ ⟨q, Cl.base hq⟩ hYc
  have hvst : v = s ∨ v = t := by
    by_contra hcon
    rw [not_or] at hcon
    exact hvY (hY2 v hvS hcon.1 hcon.2 x hx y hy hxy hxY hyY)
  have hxs := (hYZ' x hxY)
  have hys := (hYZ' y hyY)
  rcases hvst with rfl | rfl
  · rw [h.Ns] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hab : a ∈ Y ∧ b ∈ Y := by
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxs.2.1
        | exact absurd rfl hys.2.1
        | exact absurd rfl hxy
        | exact ⟨hxY, hyY⟩
        | exact ⟨hyY, hxY⟩
    have hcd := lemmaQ_half h.gr h.sS h.tS h.st h.no h.Nt h.deg3 Y hYZ' hYc hY2
      ⟨a, by rw [h.Ns]; simp, hab.1⟩
    exact ⟨hab.1, hab.2, hcd.1, hcd.2⟩
  · rw [h.Nt] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hcd : c ∈ Y ∧ d ∈ Y := by
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hxs.1
        | exact absurd rfl hys.1
        | exact absurd rfl hxy
        | exact ⟨hxY, hyY⟩
        | exact ⟨hyY, hxY⟩
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_7
    have hab := lemmaQ_half h.gr h.tS h.sS h.st.symm (fun hsp => h.no hsp.symm) h.Ns h.deg3 Y
      (fun v hv => ⟨(hYZ' v hv).2.1, (hYZ' v hv).1, (hYZ' v hv).2.2⟩) hYc
      (fun v hv hvt hvs => hY2 v hv hvs hvt) ⟨c, by rw [h.Nt]; simp, hcd.1⟩
    exact ⟨hab.1, hab.2, hcd.1, hcd.2⟩

private theorem wm__gh_jkivilin_36545d7c_7 : True := trivial

theorem Min.Qstar {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    {x y : V} (ho : OrdArc S N s t a b c d x y) :
    Cl N (Zs S s t) {x, y} a ∧ Cl N (Zs S s t) {x, y} b ∧ Cl N (Zs S s t) {x, y} c ∧
      Cl N (Zs S s t) {x, y} d := by
  classical
  let Y : Set V := {v | Cl N (Zs S s t) {x, y} v}
  have hYZ : Y ⊆ Zs S s t := by
    intro v hv
    induction hv with
    | base hx =>
      rcases hx with rfl | rfl
      · exact ho.1
      · exact ho.2.1
    | step hv _ _ _ _ _ _ _ => exact hv
  have hY2 : TwoClosed N (Zs S s t) Y :=
    ⟨hYZ, fun v hv y hy y' hy' hne hyY hy'Y => Cl.step hv hy hy' hne hyY hy'Y⟩
  by_contra hspec

  let T : Finset V := S.filter (fun v => v ∈ Y ∧ ∃ w ∈ Y, OrdArc S N s t a b c d v w)
  have hT : ∀ v, v ∈ T ↔ v ∈ S ∧ v ∈ Y ∧ ∃ w ∈ Y, OrdArc S N s t a b c d v w := fun v => by simp [T]
  have hxT : x ∈ T := (hT x).2 ⟨(h.Zmem.1 ho.1).2.2, Cl.base (Or.inl rfl), y, Cl.base (Or.inr rfl), ho⟩
  have hstep : ∀ v ∈ T, ∃ u ∈ T, v ∈ N u := by
    intro v hv
    obtain ⟨hvS, hvY, w, hwY, hvw⟩ := (hT v).1 hv
    have hvZ := h.Zmem.1 hvw.1
    have hwZ := h.Zmem.1 hvw.2.1
    obtain ⟨u, huS, huv, huw, hvu, hwu⟩ := h.cover hvS hvw.2.2.1 (fun e => hvZ.2.1 e.1) (fun e => hvZ.1 e.1)
    have hvw' : v ≠ w := fun e => h.gr.loop v hvS (e ▸ hvw.2.2.1)
    have hus : u ≠ s := by
      rintro rfl
      rw [h.Ns] at hvu hwu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvu hwu
      exact hvw.2.2.2.1 ⟨hvu.resolve_left hvZ.1, hwu.resolve_left hwZ.1⟩
    have hut : u ≠ t := by
      rintro rfl
      rw [h.Nt] at hvu hwu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvu hwu
      exact hvw.2.2.2.2 ⟨hvu.resolve_left hvZ.2.1, hwu.resolve_left hwZ.2.1⟩
    have huZ : u ∈ Zs S s t := h.Zmem.2 ⟨hut, hus, huS⟩
    have huY : u ∈ Y := Cl.step huZ hvu hwu hvw' hvY hwY
    refine ⟨u, (hT u).2 ⟨huS, huY, ?_⟩, hvu⟩
    by_contra hno
    push Not at hno
    have h1 : ((u = a ∨ u = b) ∧ (v = a ∨ v = b)) ∨ ((u = c ∨ u = d) ∧ (v = c ∨ v = d)) := by
      by_contra hc
      rw [not_or] at hc
      exact hno v hvY ⟨huZ, hvw.1, hvu, hc.1, hc.2⟩
    have h2 : ((u = a ∨ u = b) ∧ (w = a ∨ w = b)) ∨ ((u = c ∨ u = d) ∧ (w = c ∨ w = d)) := by
      by_contra hc
      rw [not_or] at hc
      exact hno w hwY ⟨huZ, hvw.2.1, hwu, hc.1, hc.2⟩
    have hv1 := hvw.2.2.2.1
    have hv2 := hvw.2.2.2.2
    apply hspec
    have key : ∀ e, e = u ∨ e = v ∨ e = w → e ∈ Y := by
      rintro e (rfl | rfl | rfl)
      · exact huY
      · exact hvY
      · exact hwY
    rcases h1 with c1 | c3 <;> rcases h2 with c2 | c4
    · exact absurd ⟨c1.2, c2.2⟩ hv1
    · refine ⟨key a ?_, key b ?_, key c ?_, key d ?_⟩ <;>
        rcases c1 with ⟨rfl | rfl, rfl | rfl⟩ <;> rcases c4 with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all
    · refine ⟨key a ?_, key b ?_, key c ?_, key d ?_⟩ <;>
        rcases c2 with ⟨rfl | rfl, rfl | rfl⟩ <;> rcases c3 with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all
    · exact absurd ⟨c3.2, c4.2⟩ hv2
  obtain ⟨K, hKT, hKne, hKc⟩ := exists_closed N T ⟨x, hxT⟩ hstep
  have hKY : (K : Set V) ⊆ Y := fun v hv => ((hT v).1 (hKT hv)).2.1
  have hq := h.lemmaQ (K : Set V) (hKY.trans hYZ) (by exact_mod_cast hKne) (fun v hv => hKc v hv)
  exact hspec ⟨Cl.inside hY2 hKY hq.1, Cl.inside hY2 hKY hq.2.1, Cl.inside hY2 hKY hq.2.2.1,
    Cl.inside hY2 hKY hq.2.2.2⟩

theorem Min.rule2 {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    {x : V} (hx : x ∈ N s) (hxt : x ≠ t) : s ∉ N x := by
  classical
  intro hsx
  apply h.no
  have hxS : x ∈ S := h.gr.sub s h.sS hx
  have hxs : x ≠ s := fun e => h.gr.loop s h.sS (e ▸ hx)
  refine ⟨{s, x}, {v | v ∈ S ∧ v ≠ s ∧ v ≠ x}, Or.inl rfl, ⟨h.tS, h.st.symm, hxt.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro v (rfl | rfl)
    · exact h.sS
    · exact hxS
  · exact fun v hv => hv.1
  · rw [Set.disjoint_left]
    rintro v (rfl | rfl) hv
    · exact hv.2.1 rfl
    · exact hv.2.2 rfl
  · rintro v (rfl | rfl)
    · exact ⟨x, hx, Or.inr rfl⟩
    · exact ⟨s, hsx, Or.inl rfl⟩
  · intro v hv
    by_contra hcon
    have hsub : N v ⊆ {s, x} := by
      intro w hw
      by_contra hw'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
      exact hcon ⟨w, hw, h.gr.sub v hv.1 hw, hw'.1, hw'.2⟩
    have := Finset.card_le_card hsub
    have h2 : ({s, x} : Finset V).card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
    have := h.deg3 v hv.1
    omega

theorem Min.four {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    {v y1 y2 z1 z2 : V} (hv : v ∈ S) (h1 : y1 ∈ N v) (h2 : y2 ∈ N v) (h3 : z1 ∈ N v) (h4 : z2 ∈ N v)
    (h12 : y1 ≠ y2) (h34 : z1 ≠ z2) (h13 : y1 ≠ z1) (h14 : y1 ≠ z2) (h23 : y2 ≠ z1) (h24 : y2 ≠ z2) : False := by
  have hsub : ({y1, y2, z1, z2} : Finset V) ⊆ N v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hc : ({y1, y2, z1, z2} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simpa using h34
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩
  have := Finset.card_le_card hsub
  have := h.deg3 v hv
  omega

theorem IsB.two {S : Finset V} {N : V → Finset V} {s t a b c d : V} {B : Set V}
    (hB : IsB S N s t a b c d B) {x y w : V} (hx : x ∈ B) (hy : y ∈ B) (ho : OrdArc S N s t a b c d x y)
    (hw : w ∈ B) (hwx : w ≠ x) (hwy : w ≠ y) : ∃ y1 ∈ N w, ∃ y2 ∈ N w, y1 ≠ y2 ∧ y1 ∈ B ∧ y2 ∈ B := by
  have hsub : ({x, y} : Set V) ⊆ B := by
    rintro v (rfl | rfl) <;> assumption
  obtain ⟨y1, h1, y2, h2, hne, c1, c2⟩ := (hB.gen x y hx hy ho w hw).two (by
    rintro (e | e)
    · exact hwx e
    · exact hwy e)
  exact ⟨y1, h1, y2, h2, hne, Cl.inside hB.closed2 hsub c1, Cl.inside hB.closed2 hsub c2⟩

theorem structure_theorem {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (hne : ¬ (a = c ∧ b = d)) (hne' : ¬ (a = d ∧ b = c)) :
    ∃ B : Set V, IsB S N s t a b c d B ∧ (CaseN S N s t a b c d ∨ CaseE S N s t a b c d B) := by
  classical
  have h3 : ({t, a, b} : Finset V).card = 3 := by rw [← h.Ns]; exact h.deg3 s h.sS
  have hab : a ≠ b := by
    rintro rfl
    have : ({t, a, a} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le t ({a} : Finset V)
    omega
  have haN : a ∈ N s := by rw [h.Ns]; simp
  have hbN : b ∈ N s := by rw [h.Ns]; simp
  have hta : t ≠ a := by
    rintro rfl
    have : ({t, t, b} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le t ({b} : Finset V)
    omega
  have htb : t ≠ b := by
    rintro rfl
    have : ({t, a, t} : Finset V).card ≤ 2 := by
      rw [show ({t, a, t} : Finset V) = {a, t} by ext x; simp <;> tauto]
      exact (Finset.card_insert_le a ({t} : Finset V)).trans (by simp)
    omega
  have hZ := @Min.Zmem V _ S N s t a b c d h
  have haZ : a ∈ Zs S s t := hZ.2 ⟨fun e => hta e.symm, fun e => h.gr.loop s h.sS (e ▸ haN), h.gr.sub s h.sS haN⟩
  have hbZ : b ∈ Zs S s t := hZ.2 ⟨fun e => htb e.symm, fun e => h.gr.loop s h.sS (e ▸ hbN), h.gr.sub s h.sS hbN⟩

  have exarc : ∃ x y, OrdArc S N s t a b c d x y := by
    by_contra hno
    push Not at hno

    have aux : ∀ p q, p ∈ N s → p ≠ t → p ∈ Zs S s t → (p = a ∨ p = b) → (q = a ∨ q = b) → p ≠ c → p ≠ d → False := by
      intro p q hp hpt hpZ hpab hqab hpc hpd
      have hpS := (hZ.1 hpZ).2.2
      have hsub : N p ⊆ {t, a, b} := by
        intro w hw
        have hwS := h.gr.sub p hpS hw
        by_cases hwt : w = t
        · simp [hwt]
        have hws : w ≠ s := fun e => h.rule2 hp hpt (e ▸ hw)
        have hwZ : w ∈ Zs S s t := hZ.2 ⟨hwt, hws, hwS⟩
        by_contra hw'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
        exact hno p w ⟨hpZ, hwZ, hw, fun e => e.2.elim hw'.2.1 hw'.2.2, fun e => e.1.elim hpc hpd⟩
      have hsub2 : N p ⊆ ({t, a, b} : Finset V).erase p := by
        intro w hw
        exact Finset.mem_erase.2 ⟨fun e => h.gr.loop p hpS (e ▸ hw), hsub hw⟩
      have hpm : p ∈ ({t, a, b} : Finset V) := by
        rcases hpab with rfl | rfl <;> simp
      have := Finset.card_le_card hsub2
      rw [Finset.card_erase_of_mem hpm, h3] at this
      have := h.deg3 p hpS
      omega
    by_cases hac : a = c ∨ a = d
    ·
      have hbc : b ≠ c := fun e => by
        rcases hac with e' | e'
        · exact hab (e'.trans e.symm)
        · exact hne' ⟨e', e⟩
      have hbd : b ≠ d := fun e => by
        rcases hac with e' | e'
        · exact hne ⟨e', e⟩
        · exact hab (e'.trans e.symm)
      exact aux b a hbN (fun e => htb e.symm) hbZ (Or.inr rfl) (Or.inl rfl) hbc hbd
    · rw [not_or] at hac
      exact aux a b haN (fun e => hta e.symm) haZ (Or.inl rfl) (Or.inr rfl) hac.1 hac.2

  let clf : V × V → Finset V := fun e => S.filter (fun v => Cl N (Zs S s t) {e.1, e.2} v)
  let arcs : Finset (V × V) := (S ×ˢ S).filter (fun e => OrdArc S N s t a b c d e.1 e.2)
  have harcs : ∀ e, e ∈ arcs ↔ OrdArc S N s t a b c d e.1 e.2 := by
    intro e
    simp only [arcs, Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
    exact fun ho => ⟨(hZ.1 ho.1).2.2, (hZ.1 ho.2.1).2.2⟩
  obtain ⟨x0, y0, h0⟩ := exarc
  obtain ⟨e0, he0, hmin⟩ := Finset.exists_min_image arcs (fun e => (clf e).card) ⟨(x0, y0), (harcs _).2 h0⟩
  have ho0 := (harcs e0).1 he0
  let B : Set V := {v | Cl N (Zs S s t) {e0.1, e0.2} v}
  have hBZ : B ⊆ Zs S s t := by
    intro v hv
    induction hv with
    | base hx =>
      rcases hx with rfl | rfl
      · exact ho0.1
      · exact ho0.2.1
    | step hv _ _ _ _ _ _ _ => exact hv
  have hB2 : TwoClosed N (Zs S s t) B :=
    ⟨hBZ, fun v hv y hy y' hy' hne hyY hy'Y => Cl.step hv hy hy' hne hyY hy'Y⟩
  have hclfB : ∀ v, v ∈ clf e0 ↔ v ∈ B := by
    intro v
    simp only [clf, Finset.mem_filter, B, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun hv => (hZ.1 (hBZ hv)).2.2
  have hgen : ∀ x y, x ∈ B → y ∈ B → OrdArc S N s t a b c d x y → ∀ v ∈ B, Cl N (Zs S s t) {x, y} v := by
    intro x y hx hy ho v hv
    have hsub : clf (x, y) ⊆ clf e0 := by
      intro w hw
      rw [hclfB]
      have hw' : Cl N (Zs S s t) {x, y} w := (Finset.mem_filter.1 hw).2
      refine Cl.inside hB2 ?_ hw'
      rintro u (rfl | rfl) <;> assumption
    have heq : clf (x, y) = clf e0 :=
      Finset.eq_of_subset_of_card_le hsub (hmin (x, y) ((harcs _).2 ho))
    have : v ∈ clf (x, y) := heq ▸ (hclfB v).2 hv
    exact (Finset.mem_filter.1 this).2
  have hq := h.Qstar ho0
  have hIsB : IsB S N s t a b c d B :=
    ⟨hB2, ⟨e0.1, e0.2, Cl.base (Or.inl rfl), Cl.base (Or.inr rfl), ho0⟩, hq, hgen⟩
  refine ⟨B, hIsB, ?_⟩
  by_cases hE : CaseE S N s t a b c d B
  · exact Or.inr hE
  left

  have htwo : ∀ w ∈ B, ∃ y1 ∈ N w, ∃ y2 ∈ N w, y1 ≠ y2 ∧ y1 ∈ B ∧ y2 ∈ B := by
    intro w hw
    have : ∃ x y, x ∈ B ∧ y ∈ B ∧ OrdArc S N s t a b c d x y ∧ x ≠ w ∧ y ≠ w := by
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_8
      by_contra hcon
      push Not at hcon
      apply hE
      refine ⟨w, hw, fun x y hx hy ho => ?_⟩
      by_contra hxy
      rw [not_or] at hxy
      exact hxy.2 (hcon x y hx hy ho hxy.1)
    obtain ⟨x, y, hx, hy, ho, hxw, hyw⟩ := this
    exact hIsB.two hx hy ho hw (Ne.symm hxw) (Ne.symm hyw)
  have hsB : s ∉ B := fun e => (hZ.1 (hBZ e)).2.1 rfl
  have htB : t ∉ B := fun e => (hZ.1 (hBZ e)).1 rfl

  have noarc : ∀ r r', r ∈ Zs S s t → r' ∈ Zs S s t → r ∉ B → r' ∉ B → r' ∉ N r := by
    intro r r' hr hr' hrB hr'B hrr
    have ho : OrdArc S N s t a b c d r r' := by
      refine ⟨hr, hr', hrr, ?_, ?_⟩
      · rintro ⟨rfl | rfl, -⟩
        · exact hrB hq.1
        · exact hrB hq.2.1
      · rintro ⟨rfl | rfl, -⟩
        · exact hrB hq.2.2.1
        · exact hrB hq.2.2.2
    have hav : ∀ v, Cl N (Zs S s t) {r, r'} v → v ∉ B := by
      intro v hv
      induction hv with
      | base hx =>
        rcases hx with rfl | rfl <;> assumption
      | step hv hy hy' hne _ _ ih ih' =>
        intro hvB
        obtain ⟨y1, h1, y2, h2, h12, b1, b2⟩ := htwo _ hvB
        exact h.four (hZ.1 hv).2.2 h1 h2 hy hy' h12 hne (fun e => ih (e ▸ b1)) (fun e => ih' (e ▸ b1))
          (fun e => ih (e ▸ b2)) (fun e => ih' (e ▸ b2))
    exact hav a (h.Qstar ho).1 hq.1
  have hall : ∀ v ∈ Zs S s t, v ∈ B := by
    intro r hr
    by_contra hrB
    have hrS := (hZ.1 hr).2.2

    have hrs : s ∈ N r := by
      by_contra hs

      have hsub : ∀ w ∈ N r, w ≠ t → w ∈ B := by
        intro w hw hwt
        have hwZ : w ∈ Zs S s t := hZ.2 ⟨hwt, fun e => hs (e ▸ hw), h.gr.sub r hrS hw⟩
        by_contra hwB
        exact noarc r w hr hwZ hrB hwB hw
      have hle : ((N r).erase t).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_erase] at hx hy
        by_contra hxy
        exact hrB (hB2.2 r hr x hx.2 y hy.2 hxy (hsub x hx.2 hx.1) (hsub y hy.2 hy.1))
      have h2 : (N r).card ≤ ((N r).erase t).card + 1 := by
        by_cases ht : t ∈ N r
        · rw [← Finset.card_erase_add_one ht]
        · rw [Finset.erase_eq_of_notMem ht]; omega
      have := h.deg3 r hrS
      omega
    obtain ⟨w, hwS, hwr, hws, hrw, hsw⟩ := h.cover hrS hrs (fun e => (hZ.1 hr).2.1 e.1) (fun e => (hZ.1 hr).1 e.1)
    have hwt : w ≠ t := by
      rintro rfl
      rw [h.Nt] at hrw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrw
      rcases hrw with e | e | e
      · exact (hZ.1 hr).2.1 e
      · exact hrB (e ▸ hq.2.2.1)
      · exact hrB (e ▸ hq.2.2.2)
    have hwZ : w ∈ Zs S s t := hZ.2 ⟨hwt, hws, hwS⟩
    have hwB : w ∈ B := by
      by_contra hwB
      exact noarc w r hwZ hr hwB hrB hrw
    obtain ⟨y1, h1, y2, h2, h12, b1, b2⟩ := htwo w hwB
    exact h.four hwS h1 h2 hrw hsw h12 (fun e => (hZ.1 hr).2.1 e) (fun e => hrB (e ▸ b1)) (fun e => hsB (e ▸ b1))
      (fun e => hrB (e ▸ b2)) (fun e => hsB (e ▸ b2))
  refine ⟨fun v hv => ?_, fun x y ho v hv => hgen x y (hall x ho.1) (hall y ho.2.1) ho v (hall v hv)⟩
  obtain ⟨y1, h1, y2, h2, h12, b1, b2⟩ := htwo v (hall v hv)
  exact ⟨y1, h1, y2, h2, h12, hBZ b1, hBZ b2⟩

private theorem wm__gh_jkivilin_36545d7c_8 : True := trivial

theorem caseE_helper {S : Finset V} {N : V → Finset V} {s t a b c d : V} {B : Set V}
    (hB : IsB S N s t a b c d B) {w0 : V}
    (hE : ∀ x y, x ∈ B → y ∈ B → OrdArc S N s t a b c d x y → x = w0 ∨ y = w0)
    {p q x y : V} (hpB : p ∈ B) (hpair : ∀ z, z ∈ N p → z ∈ B → ¬ OrdArc S N s t a b c d p z → z = q)
    (hx : x ∈ B) (hy : y ∈ B) (ho : OrdArc S N s t a b c d x y) (hpx : p ≠ x) (hpy : p ≠ y) (hpw : p ≠ w0) :
    w0 ∈ N p ∧ q ∈ N p ∧ w0 ≠ q := by
  obtain ⟨y1, h1, y2, h2, h12, b1, b2⟩ := hB.two hx hy ho hpB hpx hpy
  have cls : ∀ z, z ∈ N p → z ∈ B → z = w0 ∨ z = q := by
    intro z hz hzB
    by_cases hoz : OrdArc S N s t a b c d p z
    · exact Or.inl ((hE p z hpB hzB hoz).resolve_left hpw)
    · exact Or.inr (hpair z hz hzB hoz)
  rcases cls y1 h1 b1 with e1 | e1 <;> rcases cls y2 h2 b2 with e2 | e2
  · exact absurd (e1.trans e2.symm) h12
  · exact ⟨e1 ▸ h1, e2 ▸ h2, fun e => h12 (e1.trans (e.trans e2.symm))⟩
  · exact ⟨e2 ▸ h2, e1 ▸ h1, fun e => h12 (e1.trans (e.symm.trans e2.symm))⟩
  · exact absurd (e1.trans e2.symm) h12

theorem caseE_none_shared {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {B : Set V}
    (hB : IsB S N s t a b c d B) (hE : CaseE S N s t a b c d B) : False := by
  classical
  obtain ⟨w0, hw0, hE⟩ := hE
  obtain ⟨x0, y0, hx0, hy0, ho0⟩ := hB.arc
  have hZ := @Min.Zmem V _ S N s t a b c d h
  have hBZ := hB.closed2.1
  obtain ⟨haB, hbB, hcB, hdB⟩ := hB.special
  have loopB : ∀ v ∈ B, v ∉ N v := fun v hv => h.gr.loop v (hZ.1 (hBZ hv)).2.2

  have pa : ∀ z, z ∈ N a → z ∈ B → ¬ OrdArc S N s t a b c d a z → z = b := by
    intro z hz hzB hno
    by_contra hzb
    have hza : z ≠ a := fun e => loopB a haB (e ▸ hz)
    exact hno ⟨hBZ haB, hBZ hzB, hz, fun e => e.2.elim hza hzb, fun e => e.1.elim hac had⟩
  have pb : ∀ z, z ∈ N b → z ∈ B → ¬ OrdArc S N s t a b c d b z → z = a := by
    intro z hz hzB hno
    by_contra hza
    have hzb : z ≠ b := fun e => loopB b hbB (e ▸ hz)
    exact hno ⟨hBZ hbB, hBZ hzB, hz, fun e => e.2.elim hza hzb, fun e => e.1.elim hbc hbd⟩
  have pc : ∀ z, z ∈ N c → z ∈ B → ¬ OrdArc S N s t a b c d c z → z = d := by
    intro z hz hzB hno
    by_contra hzd
    have hzc : z ≠ c := fun e => loopB c hcB (e ▸ hz)
    exact hno ⟨hBZ hcB, hBZ hzB, hz, fun e => e.1.elim (fun e' => hac e'.symm) (fun e' => hbc e'.symm),
      fun e => e.2.elim hzc hzd⟩
  have pd : ∀ z, z ∈ N d → z ∈ B → ¬ OrdArc S N s t a b c d d z → z = c := by
    intro z hz hzB hno
    by_contra hzc
    have hzd : z ≠ d := fun e => loopB d hdB (e ▸ hz)
    exact hno ⟨hBZ hdB, hBZ hzB, hz, fun e => e.1.elim (fun e' => had e'.symm) (fun e' => hbd e'.symm),
      fun e => e.2.elim hzc hzd⟩
  have hw0e := hE x0 y0 hx0 hy0 ho0
  have hxy0 : x0 ≠ y0 := fun e => loopB x0 hx0 (e ▸ ho0.2.2.1)
  have hab : a ≠ b := fun e => loopB a haB (by
    have := h.gr.loop s h.sS
    exact absurd (e ▸ rfl : a = b) (by
      intro e'
      have h3 : ({t, a, b} : Finset V).card = 3 := by rw [← h.Ns]; exact h.deg3 s h.sS
      subst e'
      have : ({t, a, a} : Finset V).card ≤ 2 := by
        simpa using Finset.card_insert_le t ({a} : Finset V)
      omega))
  have hcd : c ≠ d := by
    intro e'
    have h3 : ({s, c, d} : Finset V).card = 3 := by rw [← h.Nt]; exact h.deg3 t h.tS
    subst e'
    have : ({s, c, c} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le s ({c} : Finset V)
    omega

  have nab : ¬ ((x0 = a ∨ x0 = b) ∧ (y0 = a ∨ y0 = b)) := ho0.2.2.2.1
  have ncd : ¬ ((x0 = c ∨ x0 = d) ∧ (y0 = c ∨ y0 = d)) := ho0.2.2.2.2

  have w0a : w0 ≠ a := by
    rintro rfl
    have hbx : b ≠ x0 := fun e => by
      rcases hw0e with e' | e'
      · exact hab (e'.symm.trans e.symm)
      · exact nab ⟨Or.inr e.symm, Or.inl e'⟩
    have hby : b ≠ y0 := fun e => by
      rcases hw0e with e' | e'
      · exact nab ⟨Or.inl e', Or.inr e.symm⟩
      · exact hab (e'.symm.trans e.symm)
    exact (caseE_helper hB hE hbB pb hx0 hy0 ho0 hbx hby (fun e => hab e.symm)).2.2 rfl
  have w0b : w0 ≠ b := by
    rintro rfl
    have hax : a ≠ x0 := fun e => by
      rcases hw0e with e' | e'
      · exact hab (e.trans e')
      · exact nab ⟨Or.inl e.symm, Or.inr e'⟩
    have hay : a ≠ y0 := fun e => by
      rcases hw0e with e' | e'
      · exact nab ⟨Or.inr e', Or.inl e.symm⟩
      · exact hab (e.trans e')
    exact (caseE_helper hB hE haB pa hx0 hy0 ho0 hax hay hab).2.2 rfl
  have w0c : w0 ≠ c := by
    rintro rfl
    have hdx : d ≠ x0 := fun e => by
      rcases hw0e with e' | e'
      · exact hcd (e'.symm.trans e.symm)
      · exact ncd ⟨Or.inr e.symm, Or.inl e'⟩
    have hdy : d ≠ y0 := fun e => by
      rcases hw0e with e' | e'
      · exact ncd ⟨Or.inl e', Or.inr e.symm⟩
      · exact hcd (e'.symm.trans e.symm)
    exact (caseE_helper hB hE hdB pd hx0 hy0 ho0 hdx hdy (fun e => hcd e.symm)).2.2 rfl
  have w0d : w0 ≠ d := by
    rintro rfl
    have hcx : c ≠ x0 := fun e => by
      rcases hw0e with e' | e'
      · exact hcd (e.trans e')
      · exact ncd ⟨Or.inl e.symm, Or.inr e'⟩
    have hcy : c ≠ y0 := fun e => by
      rcases hw0e with e' | e'
      · exact ncd ⟨Or.inr e', Or.inl e.symm⟩
      · exact hcd (e.trans e')
    exact (caseE_helper hB hE hcB pc hx0 hy0 ho0 hcx hcy hcd).2.2 rfl

  have main : ∀ p q, p ∈ B → q ∈ B → p ≠ w0 → q ≠ w0 → p ≠ q →
      (∀ z, z ∈ N p → z ∈ B → ¬ OrdArc S N s t a b c d p z → z = q) →
      (∀ z, z ∈ N q → z ∈ B → ¬ OrdArc S N s t a b c d q z → z = p) →
      ¬ OrdArc S N s t a b c d x0 y0 ∨ ¬ ((x0 = p ∨ x0 = q) ∧ (y0 = p ∨ y0 = q)) →
      (p = a ∨ p = b ∨ p = c ∨ p = d) → (q = a ∨ q = b ∨ q = c ∨ q = d) → q ∈ N p := by
    intro p q hp hq hpw hqw hpq hpp hqq hnp hps hqs
    have hnp' : ¬ ((x0 = p ∨ x0 = q) ∧ (y0 = p ∨ y0 = q)) := hnp.resolve_left (fun e => e ho0)
    by_cases hpe : p ≠ x0 ∧ p ≠ y0
    · exact (caseE_helper hB hE hp hpp hx0 hy0 ho0 hpe.1 hpe.2 hpw).2.1
    ·
      have hqx : q ≠ x0 := fun e => by
        rcases hw0e with e' | e'
        · exact hqw (e.trans e')
        · have : p = x0 := by
            by_contra hpx
            exact hpe ⟨hpx, fun e'' => hpw (e''.trans e')⟩
          exact hpq (this.trans e.symm)
      have hqy : q ≠ y0 := fun e => by
        rcases hw0e with e' | e'
        · have : p = y0 := by
            by_contra hpy
            exact hpe ⟨fun e'' => hpw (e''.trans e'), hpy⟩
          exact hpq (this.trans e.symm)
        · exact hqw (e.trans e')
      have hq' := caseE_helper hB hE hq hqq hx0 hy0 ho0 hqx hqy hqw
      have hoq : OrdArc S N s t a b c d q w0 := by
        refine ⟨hBZ hq, hBZ hw0, hq'.1, ?_, ?_⟩
        · rintro ⟨-, e | e⟩
          · exact w0a e
          · exact w0b e
        · rintro ⟨-, e | e⟩
          · exact w0c e
          · exact w0d e
      exact (caseE_helper hB hE hp hpp hq hw0 hoq hpq hpw hpw).2.1
  have sp : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d → v ≠ w0 := by
    rintro v (rfl | rfl | rfl | rfl)
    · exact fun e => w0a e.symm
    · exact fun e => w0b e.symm
    · exact fun e => w0c e.symm
    · exact fun e => w0d e.symm
  have hab' : b ∈ N a := main a b haB hbB (sp a (by simp)) (sp b (by simp)) hab pa pb
    (Or.inr (fun e => nab e)) (by simp) (by simp)
  have hba' : a ∈ N b := main b a hbB haB (sp b (by simp)) (sp a (by simp)) (fun e => hab e.symm) pb pa
    (Or.inr (fun e => nab ⟨e.1.symm, e.2.symm⟩)) (by simp) (by simp)
  have hcd' : d ∈ N c := main c d hcB hdB (sp c (by simp)) (sp d (by simp)) hcd pc pd
    (Or.inr (fun e => ncd e)) (by simp) (by simp)
  have hdc' : c ∈ N d := main d c hdB hcB (sp d (by simp)) (sp c (by simp)) (fun e => hcd e.symm) pd pc
    (Or.inr (fun e => ncd ⟨e.1.symm, e.2.symm⟩)) (by simp) (by simp)
  have zS : ∀ v ∈ B, v ≠ t ∧ v ≠ s ∧ v ∈ S := fun v hv => hZ.1 (hBZ hv)
  apply h.no
  refine ⟨{s, a, b}, {t, c, d}, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rintro v (rfl | rfl | rfl)
    · exact h.sS
    · exact (zS _ haB).2.2
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_9
    · exact (zS _ hbB).2.2
  · rintro v (rfl | rfl | rfl)
    · exact h.tS
    · exact (zS _ hcB).2.2
    · exact (zS _ hdB).2.2
  · rw [Set.disjoint_left]
    rintro v (rfl | rfl | rfl) (e | e | e)
    · exact h.st e
    · exact (zS _ hcB).2.1 e.symm
    · exact (zS _ hdB).2.1 e.symm
    · exact (zS _ haB).1 e
    · exact hac e
    · exact had e
    · exact (zS _ hbB).1 e
    · exact hbc e
    · exact hbd e
  · rintro v (rfl | rfl | rfl)
    · exact ⟨a, by rw [h.Ns]; simp, by simp⟩
    · exact ⟨b, hab', by simp⟩
    · exact ⟨a, hba', by simp⟩
  · rintro v (rfl | rfl | rfl)
    · exact ⟨c, by rw [h.Nt]; simp, by simp⟩
    · exact ⟨d, hcd', by simp⟩
    · exact ⟨c, hdc', by simp⟩

end TwoWalkers

namespace TwoWalkers

variable {V : Type*} [DecidableEq V]

private theorem wm__gh_jkivilin_36545d7c_9 : True := trivial

theorem eq_three {X : Finset V} {x y z : V} (hc : X.card = 3) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : X = {x, y, z} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [hc, Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_insert_of_notMem (by simpa using hyz),
      Finset.card_singleton]

theorem third {X : Finset V} (hc : X.card = 3) (x y : V) : ∃ z ∈ X, z ≠ x ∧ z ≠ y := by
  by_contra hcon
  push Not at hcon
  have : X ⊆ {x, y} := by
    intro z hz
    by_cases e : z = x
    · simp [e]
    · simp [hcon z hz e]
  have := (Finset.card_le_card this).trans Finset.card_le_two
  omega

theorem all_three {X : Finset V} {x y z : V} (hc : X.card = 3) (h : ∀ w ∈ X, w = x ∨ w = y ∨ w = z) :
    x ∈ X ∧ y ∈ X ∧ z ∈ X := by
  have hsub : X ⊆ {x, y, z} := by
    intro w hw
    simpa using h w hw
  have hle : ({x, y, z} : Finset V).card ≤ X.card := by rw [hc]; exact Finset.card_le_three
  have := Finset.eq_of_subset_of_card_le hsub hle
  rw [this]
  simp

section
variable {S : Finset V} {N : V → Finset V} {s t a b d : V}

theorem Min.one (h : Min S N s t a b a d) (hbd : b ≠ d) :
    (a ∈ S ∧ b ∈ S ∧ d ∈ S) ∧ (s ≠ a ∧ s ≠ b ∧ s ≠ d ∧ t ≠ a ∧ t ≠ b ∧ t ≠ d ∧ a ≠ b ∧ a ≠ d) ∧
    (s ∉ N a ∧ s ∉ N b ∧ t ∉ N a ∧ t ∉ N d) := by
  have c1 : ({t, a, b} : Finset V).card = 3 := by rw [← h.Ns]; exact h.deg3 s h.sS
  have c2 : ({s, a, d} : Finset V).card = 3 := by rw [← h.Nt]; exact h.deg3 t h.tS
  have key : ∀ x y z : V, ({x, y, z} : Finset V).card = 3 → x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro x y z hc
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at hc
      have := Finset.card_le_two (a := x) (b := z)
      omega
    · rintro rfl
      rw [Finset.insert_eq_of_mem (by simp)] at hc
      have := Finset.card_le_two (a := y) (b := x)
      omega
    · rintro rfl
      rw [Finset.pair_eq_singleton] at hc
      have := Finset.card_le_two (a := x) (b := y)
      omega
  obtain ⟨hta, htb, hab⟩ := key _ _ _ c1
  obtain ⟨hsa, hsd, had⟩ := key _ _ _ c2
  have aN : a ∈ N s := by simp [h.Ns]
  have bN : b ∈ N s := by simp [h.Ns]
  have aN' : a ∈ N t := by simp [h.Nt]
  have dN : d ∈ N t := by simp [h.Nt]
  have hsb : s ≠ b := fun e => h.gr.loop s h.sS (e ▸ bN)
  have htd : t ≠ d := fun e => h.gr.loop t h.tS (e ▸ dN)
  exact ⟨⟨h.gr.sub s h.sS aN, h.gr.sub s h.sS bN, h.gr.sub t h.tS dN⟩, ⟨hsa, hsb, hsd, hta, htb, htd, hab, had⟩,
    h.rule2 aN hta.symm, h.rule2 bN htb.symm, h.symm.rule2 aN' hsa.symm, h.symm.rule2 dN hsd.symm⟩

theorem Min.coreSplit {c : V} (h : Min S N s t a b c d) (B : Set V) (hBZ : B ⊆ Zs S s t)
    (hB : ∀ r ∈ Zs S s t, r ∉ B → ∀ x ∈ N r, ∀ y ∈ N r, x ∈ B → y ∈ B → x = y)
    (P Q : Set V) (hP : P ⊆ B) (hQ : Q ⊆ B) (hPQ : ∀ v ∈ P, v ∉ Q)
    (hs : ∃ w ∈ N s, w ∈ P) (ht : ∃ w ∈ N t, w ∈ Q)
    (cP : ∀ v ∈ P, ∃ w ∈ N v, w ∈ P ∨ (w ∈ Zs S s t ∧ w ∉ B) ∨ w = s) (cQ : ∀ v ∈ Q, ∃ w ∈ N v, w ∈ Q ∨ w = t) : False := by
  have zS : ∀ v ∈ Zs S s t, v ≠ t ∧ v ≠ s ∧ v ∈ S := fun v hv => h.Zmem.1 hv
  apply h.no
  refine ⟨{s} ∪ P ∪ {v | v ∈ Zs S s t ∧ v ∉ B}, {t} ∪ Q, Or.inl (Or.inl rfl), Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rintro v ((e | hv) | hv)
    · exact (Set.mem_singleton_iff.1 e) ▸ h.sS
    · exact (zS v (hBZ (hP hv))).2.2
    · exact (zS v hv.1).2.2
  · rintro v (e | hv)
    · exact (Set.mem_singleton_iff.1 e) ▸ h.tS
    · exact (zS v (hBZ (hQ hv))).2.2
  · rw [Set.disjoint_left]
    rintro v ((e | hv) | hv) (e' | hv')
    · exact h.st ((Set.mem_singleton_iff.1 e).symm.trans (Set.mem_singleton_iff.1 e'))
    · exact (zS v (hBZ (hQ hv'))).2.1 e
    · exact (zS v (hBZ (hP hv))).1 e'
    · exact hPQ v hv hv'
    · exact (zS v hv.1).1 e'
    · exact hv.2 (hQ hv')
  · rintro v ((e | hv) | hv)
    · obtain ⟨w, hw, hwP⟩ := hs
      exact ⟨w, (Set.mem_singleton_iff.1 e) ▸ hw, Or.inl (Or.inr hwP)⟩
    · obtain ⟨w, hw, hwP | hwR | e⟩ := cP v hv
      · exact ⟨w, hw, Or.inl (Or.inr hwP)⟩
      · exact ⟨w, hw, Or.inr hwR⟩
      · exact ⟨w, hw, Or.inl (Or.inl e)⟩
    · have hvS := (zS v hv.1).2.2
      by_contra hno
      have hall : ∀ w ∈ N v, w = t ∨ w ∈ B := by
        intro w hw
        by_contra hcon
        rw [not_or] at hcon
        by_cases e : w = s
        · exact hno ⟨w, hw, Or.inl (Or.inl e)⟩
        · exact hno ⟨w, hw, Or.inr ⟨h.Zmem.2 ⟨hcon.1, e, h.gr.sub v hvS hw⟩, hcon.2⟩⟩
      obtain ⟨x, hx, hxt, -⟩ := third (h.deg3 v hvS) t t
      obtain ⟨y, hy, hyt, hyx⟩ := third (h.deg3 v hvS) t x
      exact hyx (hB v hv.1 hv.2 y hy x hx ((hall y hy).resolve_left hyt) ((hall x hx).resolve_left hxt))
  · rintro v (e | hv)
    · obtain ⟨w, hw, hwQ⟩ := ht
      exact ⟨w, (Set.mem_singleton_iff.1 e) ▸ hw, Or.inr hwQ⟩
    · obtain ⟨w, hw, hwQ | e⟩ := cQ v hv
      · exact ⟨w, hw, Or.inr hwQ⟩
      · exact ⟨w, hw, Or.inl e⟩

theorem Zs_comm (S : Finset V) (s t : V) : Zs S t s = Zs S s t := by
  simp only [Zs]
  rw [Finset.erase_right_comm]

theorem Min.coreSplit' {c : V} (h : Min S N s t a b c d) (B : Set V) (hBZ : B ⊆ Zs S s t)
    (hB : ∀ r ∈ Zs S s t, r ∉ B → ∀ x ∈ N r, ∀ y ∈ N r, x ∈ B → y ∈ B → x = y)
    (P Q : Set V) (hP : P ⊆ B) (hQ : Q ⊆ B) (hPQ : ∀ v ∈ P, v ∉ Q)
    (hs : ∃ w ∈ N s, w ∈ P) (ht : ∃ w ∈ N t, w ∈ Q)
    (cP : ∀ v ∈ P, ∃ w ∈ N v, w ∈ P ∨ w = s) (cQ : ∀ v ∈ Q, ∃ w ∈ N v, w ∈ Q ∨ (w ∈ Zs S s t ∧ w ∉ B) ∨ w = t) : False := by
  rw [← Zs_comm S s t] at hBZ hB cQ
  exact h.symm.coreSplit B hBZ hB Q P hQ hP (fun v hv hv' => hPQ v hv' hv) ht hs cQ cP

end

structure E1 (S : Finset V) (N : V → Finset V) (s t a b d : V) : Prop where
  min : Min S N s t a b a d
  bd : b ≠ d
  thick : ∀ r ∈ Zs S s t, r ∉ ({a, b, d} : Set V) → ∀ x ∈ N r, ∀ y ∈ N r, x ∈ ({a, b, d} : Set V) → y ∈ ({a, b, d} : Set V) → x = y
  ab : b ∈ N a
  ad : d ∈ N a
  arc : d ∈ N b ∨ b ∈ N d

theorem E1.symm {S : Finset V} {N : V → Finset V} {s t a b d : V} (h : E1 S N s t a b d) : E1 S N t s a d b := by
  have e : ({a, d, b} : Set V) = {a, b, d} := by
    rw [Set.pair_comm d b]
  refine ⟨h.min.symm, h.bd.symm, ?_, h.ad, h.ab, h.arc.symm⟩
  rw [e, Zs_comm]
  exact h.thick

section
variable {S : Finset V} {N : V → Finset V} {s t a b d : V}

theorem IsB.thick {c : V} {B : Set V} (hB : IsB S N s t a b c d B) :
    ∀ r ∈ Zs S s t, r ∉ B → ∀ x ∈ N r, ∀ y ∈ N r, x ∈ B → y ∈ B → x = y := by
  intro r hr hrB x hx y hy hxB hyB
  by_contra hxy
  exact hrB (hB.closed2.2 r hr x hx y hy hxy hxB hyB)

theorem caseE_b (h : Min S N s t a b a d) (hbd : b ≠ d) {B : Set V} (hB : IsB S N s t a b a d B)
    (hE : ∀ x y, x ∈ B → y ∈ B → OrdArc S N s t a b a d x y → x = b ∨ y = b) : E1 S N s t a b d := by
  obtain ⟨⟨aS, bS, dS⟩, ⟨hsa, hsb, hsd, hta, htb, htd, hab, had⟩, -⟩ := h.one hbd
  obtain ⟨haB, hbB, -, hdB⟩ := hB.special
  have hBZ := hB.closed2.1
  have loopB : ∀ v ∈ B, v ∉ N v := fun v hv => h.gr.loop v (h.Zmem.1 (hBZ hv)).2.2

  have out : ∀ v ∈ B, v ≠ b → ∀ z ∈ N v, z ∈ B → z = b ∨ (v = a ∧ z = d) ∨ (v = d ∧ z = a) := by
    intro v hv hvb z hz hzB
    by_cases ho : OrdArc S N s t a b a d v z
    · exact Or.inl ((hE v z hv hzB ho).resolve_left hvb)
    · have hzv : z ≠ v := fun e => loopB v hv (e ▸ hz)
      have : ((v = a ∨ v = b) ∧ (z = a ∨ z = b)) ∨ ((v = a ∨ v = d) ∧ (z = a ∨ z = d)) := by
        by_contra hcon
        rw [not_or] at hcon
        exact ho ⟨hBZ hv, hBZ hzB, hz, hcon.1, hcon.2⟩
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h1 with e | e
        · rcases h2 with e' | e'
          · exact absurd (e'.trans e.symm) hzv
          · exact Or.inl e'
        · exact absurd e hvb
      · rcases h1 with e | e <;> rcases h2 with e' | e'
        · exact absurd (e'.trans e.symm) hzv
        · exact Or.inr (Or.inl ⟨e, e'⟩)
        · exact Or.inr (Or.inr ⟨e, e'⟩)
        · exact absurd (e'.trans e.symm) hzv

  have twoB : ∀ v ∈ B, v ≠ b → (∃ y1 ∈ N v, ∃ y2 ∈ N v, y1 ≠ y2 ∧ y1 ∈ B ∧ y2 ∈ B) →
      (v = a ∧ b ∈ N a ∧ d ∈ N a) ∨ (v = d ∧ b ∈ N d ∧ a ∈ N d) := by
    rintro v hv hvb ⟨y1, h1, y2, h2, h12, b1, b2⟩
    rcases out v hv hvb y1 h1 b1 with e1 | ⟨e, e1⟩ | ⟨e, e1⟩ <;> rcases out v hv hvb y2 h2 b2 with e2 | ⟨e', e2⟩ | ⟨e', e2⟩
    · exact absurd (e1.trans e2.symm) h12
    · exact Or.inl ⟨e', e' ▸ e1 ▸ h1, e' ▸ e2 ▸ h2⟩
    · exact Or.inr ⟨e', e' ▸ e1 ▸ h1, e' ▸ e2 ▸ h2⟩
    · exact Or.inl ⟨e, e ▸ e2 ▸ h2, e ▸ e1 ▸ h1⟩
    · exact absurd (e1.trans e2.symm) h12
    · exact absurd (e.symm.trans e') had
    · exact Or.inr ⟨e, e ▸ e2 ▸ h2, e ▸ e1 ▸ h1⟩
    · exact absurd (e'.symm.trans e) had
    · exact absurd (e1.trans e2.symm) h12
  obtain ⟨x0, y0, hx0, hy0, ho0⟩ := hB.arc
  have hxy0 : y0 ≠ x0 := fun e => loopB x0 hx0 (e ▸ ho0.2.2.1)
  obtain ⟨u, huB, hub, hend, harc⟩ : ∃ u ∈ B, u ≠ b ∧ (∀ v, v ≠ b → v ≠ u → v ≠ x0 ∧ v ≠ y0) ∧ (u ∈ N b ∨ b ∈ N u) := by
    rcases hE x0 y0 hx0 hy0 ho0 with e | e
    · exact ⟨y0, hy0, fun e' => hxy0 (e'.trans e.symm), fun v hv hv' => ⟨fun e' => hv (e'.trans e), hv'⟩, Or.inl (e ▸ ho0.2.2.1)⟩
    · exact ⟨x0, hx0, fun e' => hxy0 (e.trans e'.symm), fun v hv hv' => ⟨hv', fun e' => hv (e'.trans e)⟩, Or.inr (e ▸ ho0.2.2.1)⟩
  have two0 : ∀ v ∈ B, v ≠ b → v ≠ u → ∃ y1 ∈ N v, ∃ y2 ∈ N v, y1 ≠ y2 ∧ y1 ∈ B ∧ y2 ∈ B := by
    intro v hv hvb hvu
    obtain ⟨h1, h2⟩ := hend v hvb hvu
    exact hB.two hx0 hy0 ho0 hv h1 h2
  have hud : u = d := by
    by_contra hud
    have hd2 := twoB d hdB hbd.symm (two0 d hdB hbd.symm (Ne.symm hud))
    rcases hd2 with ⟨e, -⟩ | ⟨-, hbNd, -⟩
    · exact had e.symm
    have hodb : OrdArc S N s t a b a d d b := by
      refine ⟨hBZ hdB, hBZ hbB, hbNd, ?_, ?_⟩
      · rintro ⟨e | e, -⟩
        · exact had e.symm
        · exact hbd e.symm
      · rintro ⟨-, e | e⟩
        · exact hab e.symm
        · exact hbd e
    have hu2 := twoB u huB hub (hB.two hdB hbB hodb huB hud hub)
    rcases hu2 with ⟨e, -⟩ | ⟨e, -⟩
    ·
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_10
      rcases hE x0 y0 hx0 hy0 ho0 with e' | e'
      · refine ho0.2.2.2.1 ⟨Or.inr e', Or.inl ?_⟩
        by_contra hy
        exact (hend y0 (fun e'' => hxy0 (e''.trans e'.symm)) (fun e'' => hy (e''.trans e))).2 rfl
      · refine ho0.2.2.2.1 ⟨Or.inl ?_, Or.inr e'⟩
        by_contra hx
        exact (hend x0 (fun e'' => hxy0 (e'.trans e''.symm)) (fun e'' => hx (e''.trans e))).1 rfl
    · exact hud e
  have hasub : ∀ v ∈ B, v ∈ ({a, b, d} : Set V) := by
    intro v hv
    by_cases hvb : v = b
    · exact Or.inr (Or.inl hvb)
    by_cases hvu : v = u
    · exact Or.inr (Or.inr (hvu.trans hud))
    rcases twoB v hv hvb (two0 v hv hvb hvu) with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  have hBeq : B = ({a, b, d} : Set V) := by
    apply Set.eq_of_subset_of_subset hasub
    rintro v (rfl | rfl | rfl)
    · exact haB
    · exact hbB
    · exact hdB
  have ha2 := twoB a haB hab (two0 a haB hab (fun e => had (e.trans hud)))
  rcases ha2 with ⟨-, h1, h2⟩ | ⟨e, -⟩
  · exact ⟨h, hbd, hBeq ▸ hB.thick, h1, h2, hud ▸ harc⟩
  · exact absurd e had

end
end TwoWalkers

namespace TwoWalkers

variable {V : Type*} [DecidableEq V]

private theorem wm__gh_jkivilin_36545d7c_10 : True := trivial

theorem lean_form {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (hN : CaseN S N s t a b c d) {v hm : V} (hv : v ∈ Zs S s t) (hh : hm ∈ N v) (hhZ : hm ∉ Zs S s t) :
    ∃ y y', y ≠ y' ∧ y ∈ Zs S s t ∧ y' ∈ Zs S s t ∧ N v = {hm, y, y'} := by
  obtain ⟨y, hy, y', hy', hne, hyZ, hy'Z⟩ := hN.1 v hv
  refine ⟨y, y', hne, hyZ, hy'Z, ?_⟩
  have hsub : ({hm, y, y'} : Finset V) ⊆ N v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hc : ({hm, y, y'} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hne
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hhZ (e ▸ hyZ), fun e => hhZ (e ▸ hy'Z)⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, h.deg3 v (h.Zmem.1 hv).2.2])).symm

def Jset (S : Finset V) (N : V → Finset V) (s t : V) : Finset V :=
  (Zs S s t).filter (fun v => s ∈ N v ∨ t ∈ N v)

theorem cl_avoid {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (hN : CaseN S N s t a b c d) {K : Finset V} (hKJ : K ⊆ Jset S N s t) (hKc : ∀ v ∈ K, ∃ w ∈ N v, w ∈ K)
    {X : Set V} (hXZ : X ⊆ Zs S s t) (hXK : ∀ v ∈ X, v ∉ K) {v : V} (hv : Cl N (Zs S s t) X v) : v ∉ K := by
  have hZ := @Min.Zmem V _ S N s t a b c d h
  have hsZ : s ∉ Zs S s t := fun e => (hZ.1 e).2.1 rfl
  have htZ : t ∉ Zs S s t := fun e => (hZ.1 e).1 rfl
  have hclZ : ∀ u, Cl N (Zs S s t) X u → u ∈ Zs S s t := by
    intro u hu
    cases hu with
    | base hx => exact hXZ hx
    | step hu _ _ _ _ _ => exact hu
  induction hv with
  | base hx => exact hXK _ hx
  | @step v y y' hvZ hy hy' hne cy cy' ih ih' =>
    intro hvK
    have hvJ := Finset.mem_filter.1 (hKJ hvK)
    obtain ⟨hm, hhm, hhmZ⟩ : ∃ hm, hm ∈ N v ∧ hm ∉ Zs S s t := by
      rcases hvJ.2 with e | e
      · exact ⟨s, e, hsZ⟩
      · exact ⟨t, e, htZ⟩
    obtain ⟨n1, n2, -, -, -, hNv⟩ := lean_form h hN hvZ hhm hhmZ
    obtain ⟨w, hw, hwK⟩ := hKc v hvK
    have hwZ : w ∈ Zs S s t := (Finset.mem_filter.1 (hKJ hwK)).1
    rw [hNv] at hy hy' hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hy' hw
    have hyh : y ≠ hm := fun e => hhmZ (e ▸ hclZ y cy)
    have hy'h : y' ≠ hm := fun e => hhmZ (e ▸ hclZ y' cy')
    have hwh : w ≠ hm := fun e => hhmZ (e ▸ hwZ)
    rcases hy.resolve_left hyh with e1 | e1 <;> rcases hy'.resolve_left hy'h with e2 | e2 <;>
      rcases hw.resolve_left hwh with e3 | e3
    · exact hne (e1.trans e2.symm)
    · exact hne (e1.trans e2.symm)
    · exact ih (e1.trans e3.symm ▸ hwK)
    · exact ih' (e2.trans e3.symm ▸ hwK)
    · exact ih' (e2.trans e3.symm ▸ hwK)
    · exact ih (e1.trans e3.symm ▸ hwK)
    · exact hne (e1.trans e2.symm)
    · exact hne (e1.trans e2.symm)

theorem ord_meets {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (hN : CaseN S N s t a b c d) {K : Finset V} (hKJ : K ⊆ Jset S N s t) (hKc : ∀ v ∈ K, ∃ w ∈ N v, w ∈ K)
    (hne : K.Nonempty) {x y : V} (ho : OrdArc S N s t a b c d x y) : x ∈ K ∨ y ∈ K := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨k, hk⟩ := hne
  have hkZ : k ∈ Zs S s t := (Finset.mem_filter.1 (hKJ hk)).1
  refine cl_avoid h hN hKJ hKc (X := {x, y}) ?_ ?_ (hN.2 x y ho k hkZ) hk
  · rintro v (rfl | rfl)
    · exact ho.1
    · exact ho.2.1
  · rintro v (rfl | rfl)
    · exact hcon.1
    · exact hcon.2

theorem exists_closed_J {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (hns : a ∉ N t ∨ b ∉ N t) :
    ∃ K : Finset V, K ⊆ Jset S N s t ∧ K.Nonempty ∧ ∀ v ∈ K, ∃ w ∈ N v, w ∈ K := by
  classical
  have hZ := @Min.Zmem V _ S N s t a b c d h
  have hJ : ∀ v, v ∈ Jset S N s t ↔ v ∈ Zs S s t ∧ (s ∈ N v ∨ t ∈ N v) := fun v => by simp [Jset]

  have one : ∀ (s t a b c d : V), Min S N s t a b c d → ∀ w, w ∈ S → w ≠ s → w ≠ t → s ∈ N w →
      ∃ v, v ∈ S ∧ v ≠ s ∧ v ≠ t ∧ (s ∈ N v ∨ t ∈ N v) ∧ w ∈ N v := by
    intro s t a b c d h w hwS hws hwt hsw
    obtain ⟨v, hvS, hvw, hvs, hwv, hsv⟩ := h.cover hwS hsw (fun e => hws e.1) (fun e => hwt e.1)
    by_cases hvt : v = t
    · subst hvt

      obtain ⟨u, huS, hut, huw, htu, hwu⟩ := h.cover h.tS hwv (fun e => h.st e.1.symm) (fun e => hws e.2)
      have hus : u ≠ s := by
        rintro rfl
        exact h.rule2 hwu hwt hsw
      exact ⟨u, huS, hus, hut, Or.inr htu, hwu⟩
    · exact ⟨v, hvS, hvs, hvt, Or.inl hsv, hwv⟩
  have hx : ∃ x, x ∈ Jset S N s t := by

    have h3 : ({t, a, b} : Finset V).card = 3 := by rw [← h.Ns]; exact h.deg3 s h.sS
    have hta : t ≠ a := by
      rintro rfl
      have : ({t, t, b} : Finset V).card ≤ 2 := by
        simpa using Finset.card_insert_le t ({b} : Finset V)
      omega
    have htb : t ≠ b := by
      rintro rfl
      have : ({t, a, t} : Finset V).card ≤ 2 := by
        rw [show ({t, a, t} : Finset V) = {a, t} by ext x; simp <;> tauto]
        exact (Finset.card_insert_le a ({t} : Finset V)).trans (by simp)
      omega
    have haN : a ∈ N s := by rw [h.Ns]; simp
    have hbN : b ∈ N s := by rw [h.Ns]; simp
    have key : ∀ e, e ∈ N s → e ≠ t → e ∉ N t → ∃ x, x ∈ Jset S N s t := by
      intro e heN het hetN
      obtain ⟨v, hvS, hvs, hve, hsv, hev⟩ := h.cover h.sS heN (fun e' => het e'.2) (fun e' => h.st e'.1)
      have hvt : v ≠ t := fun e' => hetN (e' ▸ hev)
      exact ⟨v, (hJ v).2 ⟨hZ.2 ⟨hvt, hvs, hvS⟩, Or.inl hsv⟩⟩
    rcases hns with hn | hn
    · exact key a haN (fun e => hta e.symm) hn
    · exact key b hbN (fun e => htb e.symm) hn
  refine exists_closed N (Jset S N s t) hx ?_
  intro w hw
  obtain ⟨hwZ, hw'⟩ := (hJ w).1 hw
  obtain ⟨hwt, hws, hwS⟩ := hZ.1 hwZ
  rcases hw' with e | e
  · obtain ⟨v, hvS, hvs, hvt, hv', hwv⟩ := one s t a b c d h w hwS hws hwt e
    exact ⟨v, (hJ v).2 ⟨hZ.2 ⟨hvt, hvs, hvS⟩, hv'⟩, hwv⟩
  · obtain ⟨v, hvS, hvt, hvs, hv', hwv⟩ := one t s c d a b h.symm w hwS hwt hws e
    exact ⟨v, (hJ v).2 ⟨hZ.2 ⟨hvt, hvs, hvS⟩, hv'.symm⟩, hwv⟩

theorem Min.cover_Z {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    {x y : V} (ho : OrdArc S N s t a b c d x y) :
    ∃ w ∈ Zs S s t, w ≠ x ∧ w ≠ y ∧ x ∈ N w ∧ y ∈ N w := by
  have hZ := @Min.Zmem V _ S N s t a b c d h
  have hxZ := hZ.1 ho.1
  have hyZ := hZ.1 ho.2.1
  obtain ⟨u, huS, hux, huy, hxu, hyu⟩ := h.cover hxZ.2.2 ho.2.2.1 (fun e => hxZ.2.1 e.1) (fun e => hxZ.1 e.1)
  have hus : u ≠ s := by
    rintro rfl
    rw [h.Ns] at hxu hyu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hyu
    exact ho.2.2.2.1 ⟨hxu.resolve_left hxZ.1, hyu.resolve_left hyZ.1⟩
  have hut : u ≠ t := by
    rintro rfl
    rw [h.Nt] at hxu hyu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hyu
    exact ho.2.2.2.2 ⟨hxu.resolve_left hxZ.2.1, hyu.resolve_left hyZ.2.1⟩
  exact ⟨u, hZ.2 ⟨hut, hus, huS⟩, hux, huy, hxu, hyu⟩

structure KC (S : Finset V) (N : V → Finset V) (s t : V) (K : Finset V) : Prop where
  sub : K ⊆ Jset S N s t
  ne : K.Nonempty
  closed : ∀ v ∈ K, ∃ w ∈ N v, w ∈ K
  min : ∀ K' : Finset V, K' ⊆ K → K'.Nonempty → (∀ v ∈ K', ∃ w ∈ N v, w ∈ K') → K' = K

theorem exists_KC {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (hns : a ∉ N t ∨ b ∉ N t) : ∃ K, KC S N s t K := by
  classical
  obtain ⟨K0, hK0J, hK0ne, hK0c⟩ := exists_closed_J h hns
  let F : Finset (Finset V) := (Jset S N s t).powerset.filter
    (fun K => K.Nonempty ∧ ∀ v ∈ K, ∃ w ∈ N v, w ∈ K)
  have hF : ∀ K, K ∈ F ↔ K ⊆ Jset S N s t ∧ K.Nonempty ∧ ∀ v ∈ K, ∃ w ∈ N v, w ∈ K := by
    intro K; simp [F]
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image F Finset.card ⟨K0, (hF K0).2 ⟨hK0J, hK0ne, hK0c⟩⟩
  obtain ⟨hKJ, hKne, hKc⟩ := (hF K).1 hK
  exact ⟨K, hKJ, hKne, hKc, fun K' hK' hne' hc' =>
    Finset.eq_of_subset_of_card_le hK' (hmin K' ((hF K').2 ⟨hK'.trans hKJ, hne', hc'⟩))⟩

theorem KC.inj {S : Finset V} {N : V → Finset V} {s t : V} {K : Finset V} (hK : KC S N s t K)
    (f : V → V) (hf : ∀ v ∈ K, f v ∈ N v ∧ f v ∈ K) : K.image f = K ∧ Set.InjOn f K := by
  classical
  have himg : K.image f = K := by
    apply hK.min
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      exact (hf u hu).2
    · obtain ⟨k, hk⟩ := hK.ne
      exact ⟨f k, Finset.mem_image_of_mem f hk⟩
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨f (f u), (hf (f u) (hf u hu).2).1, Finset.mem_image_of_mem f (hf u hu).2⟩
  exact ⟨himg, Finset.card_image_iff.1 (by rw [himg])⟩

theorem KC.uniq {S : Finset V} {N : V → Finset V} {s t : V} {K : Finset V} (hK : KC S N s t K)
    {k w1 w2 : V} (hk : k ∈ K) (h1 : w1 ∈ N k) (h1K : w1 ∈ K) (h2 : w2 ∈ N k) (h2K : w2 ∈ K) : w1 = w2 := by
  classical
  by_contra hne
  have hex : ∀ v, ∃ w, v ∈ K → w ∈ N v ∧ w ∈ K := by
    intro v
    by_cases hv : v ∈ K
    · obtain ⟨w, hw, hwK⟩ := hK.closed v hv
      exact ⟨w, fun _ => ⟨hw, hwK⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose g hg using hex
  have hf1 : ∀ v ∈ K, Function.update g k w1 v ∈ N v ∧ Function.update g k w1 v ∈ K := by
    intro v hv
    by_cases hvk : v = k
    · subst hvk; simpa using ⟨h1, h1K⟩
    · simpa [Function.update_of_ne hvk] using hg v hv
  have hf2 : ∀ v ∈ K, Function.update g k w2 v ∈ N v ∧ Function.update g k w2 v ∈ K := by
    intro v hv
    by_cases hvk : v = k
    · subst hvk; simpa using ⟨h2, h2K⟩
    · simpa [Function.update_of_ne hvk] using hg v hv
  obtain ⟨himg1, -⟩ := hK.inj _ hf1
  obtain ⟨-, hinj2⟩ := hK.inj _ hf2
  have : w2 ∈ K.image (Function.update g k w1) := by rw [himg1]; exact h2K
  obtain ⟨j, hj, hjw⟩ := Finset.mem_image.1 this
  have hjk : j ≠ k := by
    rintro rfl
    simp at hjw
    exact hne hjw
  rw [Function.update_of_ne hjk] at hjw
  have e1 : Function.update g k w2 j = w2 := by rw [Function.update_of_ne hjk]; exact hjw
  have e2 : Function.update g k w2 k = w2 := by simp
  exact hjk (hinj2 hj hk (e1.trans e2.symm))

def Pair (a b c d x y : V) : Prop :=
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_11
  ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) ∨ ((x = c ∨ x = d) ∧ (y = c ∨ y = d))

private theorem wm__gh_jkivilin_36545d7c_11 : True := trivial

theorem ordArc_iff {S : Finset V} {N : V → Finset V} {s t a b c d x y : V} :
    OrdArc S N s t a b c d x y ↔ x ∈ Zs S s t ∧ y ∈ Zs S s t ∧ y ∈ N x ∧ ¬ Pair a b c d x y := by
  unfold OrdArc Pair
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, fun e => e.elim h4 h5⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun e => h4 (Or.inl e), fun e => h4 (Or.inr e)⟩

structure NK (S : Finset V) (N : V → Finset V) (s t a b c d : V) (K : Finset V) (nx sp : V → V) : Prop where
  h : Min S N s t a b c d
  hN : CaseN S N s t a b c d
  hK : KC S N s t K
  form : ∀ k ∈ K, nx k ∈ K ∧ sp k ∈ Zs S s t ∧ sp k ∉ K ∧ (N k = {s, nx k, sp k} ∨ N k = {t, nx k, sp k})

theorem exists_NK {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (hN : CaseN S N s t a b c d) (hns : a ∉ N t ∨ b ∉ N t) : ∃ K nx sp, NK S N s t a b c d K nx sp := by
  classical
  obtain ⟨K, hK⟩ := exists_KC h hns
  have hZ := @Min.Zmem V _ S N s t a b c d h
  have hsZ : s ∉ Zs S s t := fun e => (hZ.1 e).2.1 rfl
  have htZ : t ∉ Zs S s t := fun e => (hZ.1 e).1 rfl
  have hex : ∀ k, ∃ n p, k ∈ K → n ∈ K ∧ p ∈ Zs S s t ∧ p ∉ K ∧ (N k = {s, n, p} ∨ N k = {t, n, p}) := by
    intro k
    by_cases hk : k ∈ K
    swap
    · exact ⟨k, k, fun e => absurd e hk⟩
    have hkJ := Finset.mem_filter.1 (hK.sub hk)
    obtain ⟨w, hw, hwK⟩ := hK.closed k hk
    have hwZ : w ∈ Zs S s t := (Finset.mem_filter.1 (hK.sub hwK)).1
    have gen : ∀ hm, hm ∈ N k → hm ∉ Zs S s t →
        ∃ n p, n ∈ K ∧ p ∈ Zs S s t ∧ p ∉ K ∧ N k = {hm, n, p} := by
      intro hm hhm hhmZ
      obtain ⟨y, y', hne, hyZ, hy'Z, hNk⟩ := lean_form h hN hkJ.1 hhm hhmZ
      rw [hNk] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.resolve_left (fun e => hhmZ (e ▸ hwZ)) with e | e
      · refine ⟨y, y', e ▸ hwK, hy'Z, fun hy'K => hne ?_, hNk⟩
        exact hK.uniq hk (by rw [hNk]; simp) (e ▸ hwK) (by rw [hNk]; simp) hy'K
      · refine ⟨y', y, e ▸ hwK, hyZ, fun hyK => hne ?_, ?_⟩
        · exact hK.uniq hk (by rw [hNk]; simp) hyK (by rw [hNk]; simp) (e ▸ hwK)
        · rw [hNk]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rcases hkJ.2 with e | e
    · obtain ⟨n, p, h1, h2, h3, h4⟩ := gen s e hsZ
      exact ⟨n, p, fun _ => ⟨h1, h2, h3, Or.inl h4⟩⟩
    · obtain ⟨n, p, h1, h2, h3, h4⟩ := gen t e htZ
      exact ⟨n, p, fun _ => ⟨h1, h2, h3, Or.inr h4⟩⟩
  choose nx sp hform using hex
  exact ⟨K, nx, sp, h, hN, hK, hform⟩

namespace NK

variable {S : Finset V} {N : V → Finset V} {s t a b c d : V} {K : Finset V} {nx sp : V → V}

theorem kZ (H : NK S N s t a b c d K nx sp) {k : V} (hk : k ∈ K) : k ∈ Zs S s t :=
  (Finset.mem_filter.1 (H.hK.sub hk)).1

theorem nxN (H : NK S N s t a b c d K nx sp) {k : V} (hk : k ∈ K) : nx k ∈ N k := by
  rcases (H.form k hk).2.2.2 with e | e <;> rw [e] <;> simp

theorem spN (H : NK S N s t a b c d K nx sp) {k : V} (hk : k ∈ K) : sp k ∈ N k := by
  rcases (H.form k hk).2.2.2 with e | e <;> rw [e] <;> simp

theorem outZ (H : NK S N s t a b c d K nx sp) {k w : V} (hk : k ∈ K) (hw : w ∈ N k) (hwZ : w ∈ Zs S s t) :
    w = nx k ∨ w = sp k := by
  have hZ := @Min.Zmem V _ S N s t a b c d H.h
  rcases (H.form k hk).2.2.2 with e | e <;> rw [e] at hw <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  · exact hw.resolve_left (fun e' => (hZ.1 hwZ).2.1 e')
  · exact hw.resolve_left (fun e' => (hZ.1 hwZ).1 e')

theorem inK (H : NK S N s t a b c d K nx sp) {k w : V} (hk : k ∈ K) (hw : w ∈ N k) (hwK : w ∈ K) : w = nx k :=
  (H.outZ hk hw (H.kZ hwK)).resolve_right (fun e => (H.form k hk).2.2.1 (e ▸ hwK))

theorem nx_inj (H : NK S N s t a b c d K nx sp) : Set.InjOn nx K :=
  (H.hK.inj nx (fun v hv => ⟨H.nxN hv, (H.form v hv).1⟩)).2

theorem pred (H : NK S N s t a b c d K nx sp) {k : V} (hk : k ∈ K) : ∃ j ∈ K, nx j = k := by
  classical
  have himg := (H.hK.inj nx (fun v hv => ⟨H.nxN hv, (H.form v hv).1⟩)).1
  have : k ∈ K.image nx := by rw [himg]; exact hk
  obtain ⟨j, hj, e⟩ := Finset.mem_image.1 this
  exact ⟨j, hj, e⟩

theorem all_of_pred (H : NK S N s t a b c d K nx sp) (W : Finset V) (hW : W ⊆ K) (hne : W.Nonempty)
    (hp : ∀ w ∈ W, ∃ v ∈ W, nx v = w) : W = K := by
  classical
  obtain ⟨K', hK'W, hK'ne, hK'c⟩ := exists_closed N W hne (fun w hw => by
    obtain ⟨v, hv, e⟩ := hp w hw
    exact ⟨v, hv, e ▸ H.nxN (hW hv)⟩)
  have := H.hK.min K' (hK'W.trans hW) hK'ne hK'c
  exact Finset.Subset.antisymm hW (this ▸ hK'W)

theorem offK (H : NK S N s t a b c d K nx sp) {p q : V} (hp : p ∈ Zs S s t) (hq : q ∈ Zs S s t)
    (hpK : p ∉ K) (hqK : q ∉ K) (hpq : q ∈ N p) : Pair a b c d p q := by
  by_contra hno
  have ho : OrdArc S N s t a b c d p q := ordArc_iff.2 ⟨hp, hq, hpq, hno⟩
  rcases ord_meets H.h H.hN H.hK.sub H.hK.closed H.hK.ne ho with e | e
  · exact hpK e
  · exact hqK e

theorem cov3 (H : NK S N s t a b c d K nx sp) {k : V} (hk : k ∈ K) (hno : ¬ Pair a b c d k (nx k)) :
    ∃ v ∈ Zs S s t, v ∉ K ∧ k ∈ N v ∧ nx k ∈ N v := by
  have ho : OrdArc S N s t a b c d k (nx k) :=
    ordArc_iff.2 ⟨H.kZ hk, H.kZ (H.form k hk).1, H.nxN hk, hno⟩
  obtain ⟨v, hvZ, hvk, hvn, hkv, hnv⟩ := H.h.cover_Z ho
  refine ⟨v, hvZ, fun hvK => ?_, hkv, hnv⟩
  have e1 := H.inK hvK hkv hk
  have e2 := H.inK hvK hnv (H.form k hk).1
  have hloop : nx k ≠ k := fun e => H.h.gr.loop k (H.h.Zmem.1 (H.kZ hk)).2.2 (by
    have := H.nxN hk
    rwa [e] at this)
  exact hloop (e2.trans e1.symm)

theorem cov2 (H : NK S N s t a b c d K nx sp) {p k : V} (hp : p ∈ Zs S s t) (hpK : p ∉ K) (hk : k ∈ K)
    (hpk : k ∈ N p) (hno : ¬ Pair a b c d p k) :
    (∃ w ∈ K, nx w = k ∧ sp w = p) ∨
      (∃ v ∈ Zs S s t, v ∉ K ∧ v ≠ p ∧ Pair a b c d v p ∧ p ∈ N v ∧ k ∈ N v) := by
  have ho : OrdArc S N s t a b c d p k := ordArc_iff.2 ⟨hp, H.kZ hk, hpk, hno⟩
  obtain ⟨v, hvZ, hvp, hvk, hpv, hkv⟩ := H.h.cover_Z ho
  by_cases hvK : v ∈ K
  · left
    have e1 := H.inK hvK hkv hk
    have e2 := (H.outZ hvK hpv hp).resolve_left (fun e => hpK (e ▸ (H.form v hvK).1))
    exact ⟨v, hvK, e1.symm, e2.symm⟩
  · exact Or.inr ⟨v, hvZ, hvK, hvp, H.offK hvZ hp hvK hpK hpv, hpv, hkv⟩

theorem cov1 (H : NK S N s t a b c d K nx sp) {w : V} (hw : w ∈ K) (hno : ¬ Pair a b c d w (sp w)) :
    (∃ v ∈ K, nx v = w ∧ sp v = sp w) ∨
      (∃ v ∈ Zs S s t, v ∉ K ∧ v ≠ sp w ∧ Pair a b c d v (sp w) ∧ sp w ∈ N v ∧ w ∈ N v) := by
  have hpZ := (H.form w hw).2.1
  have hpK := (H.form w hw).2.2.1
  have ho : OrdArc S N s t a b c d w (sp w) := ordArc_iff.2 ⟨H.kZ hw, hpZ, H.spN hw, hno⟩
  obtain ⟨v, hvZ, hvw, hvp, hwv, hpv⟩ := H.h.cover_Z ho
  by_cases hvK : v ∈ K
  · left
    have e1 := H.inK hvK hwv hw
    have e2 := (H.outZ hvK hpv hpZ).resolve_left (fun e => hpK (e ▸ (H.form v hvK).1))
    exact ⟨v, hvK, e1.symm, e2.symm⟩
  · exact Or.inr ⟨v, hvZ, hvK, hvp, H.offK hvZ hpZ hvK hpK hpv, hpv, hwv⟩

theorem loopZ (H : NK S N s t a b c d K nx sp) {v : V} (hv : v ∈ Zs S s t) : v ∉ N v :=
  H.h.gr.loop v (H.h.Zmem.1 hv).2.2

theorem two (H : NK S N s t a b c d K nx sp) {v : V} (hv : v ∈ Zs S s t) :
    ∃ y ∈ N v, ∃ y' ∈ N v, y ≠ y' ∧ y ∈ Zs S s t ∧ y' ∈ Zs S s t := H.hN.1 v hv

theorem nonspecial_all (H : NK S N s t a b c d K nx sp) {u : V} (hu : u ∈ Zs S s t) (huK : u ∉ K)
    (hns : ∀ y, ¬ Pair a b c d u y ∧ ¬ Pair a b c d y u) : ∀ k ∈ K, sp k = u := by
  classical
  obtain ⟨y, hy, -, -, -, hyZ, -⟩ := H.two hu
  have hyK : y ∈ K := by
    by_contra hyK
    exact (hns y).1 (H.offK hu hyZ huK hyK hy)
  let W : Finset V := K.filter (fun w => sp w = u)
  have hW : ∀ w, w ∈ W ↔ w ∈ K ∧ sp w = u := fun w => by simp [W]
  have hne : W.Nonempty := by
    rcases H.cov2 hu huK hyK hy (hns y).1 with ⟨w, hw, -, e⟩ | ⟨v, -, -, -, hp, -⟩
    · exact ⟨w, (hW w).2 ⟨hw, e⟩⟩
    · exact absurd hp (hns v).2
  have hWK : W = K := by
    refine H.all_of_pred W (Finset.filter_subset _ _) hne ?_
    intro w hw
    obtain ⟨hwK, e⟩ := (hW w).1 hw
    rcases H.cov1 hwK (by rw [e]; exact (hns w).2) with ⟨v, hv, e1, e2⟩ | ⟨v, -, -, -, hp, -⟩
    · exact ⟨v, (hW v).2 ⟨hv, e2.trans e⟩, e1⟩
    · rw [e] at hp; exact absurd hp (hns v).2
  intro k hk
  exact ((hW k).1 (hWK ▸ hk)).2

end NK

theorem ordArc_symm {S : Finset V} {N : V → Finset V} {s t a b c d x y : V} :
    OrdArc S N t s c d a b x y ↔ OrdArc S N s t a b c d x y := by
  unfold OrdArc; rw [Zs_comm]; tauto

theorem ordArc_swap {S : Finset V} {N : V → Finset V} {s t a b c d x y : V} :
    OrdArc S N s t b a c d x y ↔ OrdArc S N s t a b c d x y := by
  unfold OrdArc; tauto

theorem Min.swap {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d) :
    Min S N s t b a c d :=
  ⟨h.gr, h.ih, h.no, h.sS, h.tS, h.st, h.deg3, by rw [h.Ns]; ext x; simp <;> tauto, h.Nt⟩

theorem CaseN.symm {S : Finset V} {N : V → Finset V} {s t a b c d : V} (hN : CaseN S N s t a b c d) :
    CaseN S N t s c d a b := by
  unfold CaseN
  rw [Zs_comm]
  exact ⟨hN.1, fun x y ho v hv => hN.2 x y (ordArc_symm.1 ho) v hv⟩

theorem CaseN.swap {S : Finset V} {N : V → Finset V} {s t a b c d : V} (hN : CaseN S N s t a b c d) :
    CaseN S N s t b a c d :=
  ⟨hN.1, fun x y ho v hv => hN.2 x y (ordArc_swap.1 ho) v hv⟩

theorem Jset_comm (S : Finset V) (N : V → Finset V) (s t : V) : Jset S N t s = Jset S N s t := by
  unfold Jset; rw [Zs_comm]; ext v; simp only [Finset.mem_filter]; tauto

theorem NK.symm {S : Finset V} {N : V → Finset V} {s t a b c d : V} {K : Finset V} {nx sp : V → V}
    (H : NK S N s t a b c d K nx sp) : NK S N t s c d a b K nx sp := by
  refine ⟨H.h.symm, H.hN.symm, ⟨by rw [Jset_comm]; exact H.hK.sub, H.hK.ne, H.hK.closed, H.hK.min⟩, ?_⟩
  intro k hk
  rw [Zs_comm]
  obtain ⟨h1, h2, h3, h4⟩ := H.form k hk
  exact ⟨h1, h2, h3, h4.symm⟩

theorem NK.swap {S : Finset V} {N : V → Finset V} {s t a b c d : V} {K : Finset V} {nx sp : V → V}
    (H : NK S N s t a b c d K nx sp) : NK S N s t b a c d K nx sp :=
  ⟨H.h.swap, H.hN.swap, H.hK, H.form⟩

structure NK0 (S : Finset V) (N : V → Finset V) (s t a b c d : V) (K : Finset V) (nx sp : V → V) : Prop
    extends NK S N s t a b c d K nx sp where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  aZ : a ∈ Zs S s t
  bZ : b ∈ Zs S s t
  cZ : c ∈ Zs S s t
  dZ : d ∈ Zs S s t

namespace NK0

variable {S : Finset V} {N : V → Finset V} {s t a b c d : V} {K : Finset V} {nx sp : V → V}

theorem pair_cases (H : NK0 S N s t a b c d K nx sp) {x y : V} (hp : Pair a b c d x y) (hxy : x ≠ y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c) := by
  rcases hp with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all

theorem partner_unique (H : NK0 S N s t a b c d K nx sp) {x y z : V} (h1 : Pair a b c d x y) (h2 : Pair a b c d x z)
    (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  have ab := H.ab; have ac := H.ac; have ad := H.ad; have bc := H.bc; have bd := H.bd; have cd := H.cd
  rcases H.pair_cases h1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases H.pair_cases h2 hxz with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    first
      | exact e2.symm
      | exact absurd e1 ab | exact absurd e1.symm ab | exact absurd e1 ac | exact absurd e1.symm ac
      | exact absurd e1 ad | exact absurd e1.symm ad | exact absurd e1 bc | exact absurd e1.symm bc
      | exact absurd e1 bd | exact absurd e1.symm bd | exact absurd e1 cd | exact absurd e1.symm cd

theorem pair_symm {x y : V} (hp : Pair a b c d x y) : Pair a b c d y x := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨h2, h1⟩

theorem toK (H : NK0 S N s t a b c d K nx sp) {e : V} (he : e ∈ Zs S s t) (heK : e ∉ K) : ∃ w ∈ N e, w ∈ K := by
  obtain ⟨y, hy, y', hy', hne, hyZ, hy'Z⟩ := H.two he
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_12
  by_contra hcon
  push Not at hcon
  have h1 := H.offK he hyZ heK (hcon y hy) hy
  have h2 := H.offK he hy'Z heK (hcon y' hy') hy'
  exact hne (H.partner_unique h1 h2 (fun e' => H.loopZ he (e' ▸ hy)) (fun e' => H.loopZ he (e' ▸ hy')))

private theorem wm__gh_jkivilin_36545d7c_12 : True := trivial

theorem n3ab (H : NK0 S N s t a b c d K nx sp) (haK : a ∉ K) (hbK : b ∉ K) (h1 : b ∈ N a) (h2 : a ∈ N b) : False := by
  have hZ := @Min.Zmem V _ S N s t a b c d H.h
  apply H.h.no
  refine ⟨{s, a, b}, insert t (insert c (K : Set V)), by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rintro v (rfl | rfl | rfl)
    · exact H.h.sS
    · exact (hZ.1 H.aZ).2.2
    · exact (hZ.1 H.bZ).2.2
  · rintro v (rfl | rfl | hv)
    · exact H.h.tS
    · exact (hZ.1 H.cZ).2.2
    · exact (hZ.1 (H.kZ hv)).2.2
  · rw [Set.disjoint_left]
    rintro v (rfl | rfl | rfl) (e | e | e)
    · exact H.h.st e
    · exact (hZ.1 H.cZ).2.1 e.symm
    · exact (hZ.1 (H.kZ e)).2.1 rfl
    · exact (hZ.1 H.aZ).1 e
    · exact H.ac e
    · exact haK e
    · exact (hZ.1 H.bZ).1 e
    · exact H.bc e
    · exact hbK e
  · rintro v (rfl | rfl | rfl)
    · exact ⟨a, by rw [H.h.Ns]; simp, by simp⟩
    · exact ⟨b, h1, by simp⟩
    · exact ⟨a, h2, by simp⟩
  · rintro v (rfl | rfl | hv)
    · exact ⟨c, by rw [H.h.Nt]; simp, by simp⟩
    · by_cases hcK : v ∈ K
      · exact ⟨nx v, H.nxN hcK, Or.inr (Or.inr (H.form v hcK).1)⟩
      · obtain ⟨w, hw, hwK⟩ := H.toK H.cZ hcK
        exact ⟨w, hw, Or.inr (Or.inr hwK)⟩
    · exact ⟨nx v, H.nxN hv, Or.inr (Or.inr (H.form v hv).1)⟩

theorem n3cd (H : NK0 S N s t a b c d K nx sp) (hcK : c ∉ K) (hdK : d ∉ K) (h1 : d ∈ N c) (h2 : c ∈ N d) : False := by
  have hZ := @Min.Zmem V _ S N s t a b c d H.h
  apply H.h.no
  refine ⟨insert s (insert a (K : Set V)), {t, c, d}, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rintro v (rfl | rfl | hv)
    · exact H.h.sS
    · exact (hZ.1 H.aZ).2.2
    · exact (hZ.1 (H.kZ hv)).2.2
  · rintro v (rfl | rfl | rfl)
    · exact H.h.tS
    · exact (hZ.1 H.cZ).2.2
    · exact (hZ.1 H.dZ).2.2
  · rw [Set.disjoint_left]
    rintro v (rfl | rfl | hv) (e | e | e)
    · exact H.h.st e
    · exact (hZ.1 H.cZ).2.1 e.symm
    · exact (hZ.1 H.dZ).2.1 e.symm
    · exact (hZ.1 H.aZ).1 e
    · exact H.ac e
    · exact H.ad e
    · exact (hZ.1 (H.kZ hv)).1 e
    · exact hcK (e ▸ hv)
    · exact hdK (e ▸ hv)
  · rintro v (rfl | rfl | hv)
    · exact ⟨a, by rw [H.h.Ns]; simp, by simp⟩
    · by_cases haK : v ∈ K
      · exact ⟨nx v, H.nxN haK, Or.inr (Or.inr (H.form v haK).1)⟩
      · obtain ⟨w, hw, hwK⟩ := H.toK H.aZ haK
        exact ⟨w, hw, Or.inr (Or.inr hwK)⟩
    · exact ⟨nx v, H.nxN hv, Or.inr (Or.inr (H.form v hv).1)⟩
  · rintro v (rfl | rfl | rfl)
    · exact ⟨c, by rw [H.h.Nt]; simp, by simp⟩
    · exact ⟨d, h1, by simp⟩
    · exact ⟨c, h2, by simp⟩

theorem n3 (H : NK0 S N s t a b c d K nx sp) {p q : V} (hpK : p ∉ K) (hqK : q ∉ K) (hpq : Pair a b c d p q)
    (hne : p ≠ q) (h1 : q ∈ N p) (h2 : p ∈ N q) : False := by
  rcases H.pair_cases hpq hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H.n3ab hpK hqK h1 h2
  · exact H.n3ab hqK hpK h2 h1
  · exact H.n3cd hpK hqK h1 h2
  · exact H.n3cd hqK hpK h2 h1

theorem special_off (H : NK0 S N s t a b c d K nx sp) {u : V} (hu : u ∈ Zs S s t) (huK : u ∉ K) :
    u = a ∨ u = b ∨ u = c ∨ u = d := by
  classical
  by_contra hsp
  simp only [not_or] at hsp
  have hns : ∀ y, ¬ Pair a b c d u y ∧ ¬ Pair a b c d y u := by
    intro y
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> tauto
  have hall := H.nonspecial_all hu huK hns
  obtain ⟨k0, hk0⟩ := H.hK.ne

  have spK : ∀ e, e ∈ Zs S s t → (e = a ∨ e = b ∨ e = c ∨ e = d) → e ∈ K := by
    intro e he hes
    by_contra heK
    have heu : e ≠ u := by
      rintro rfl
      tauto
    obtain ⟨z1, h1, z2, h2, hne, hz1, hz2⟩ := H.two he
    have cls : ∀ z, z ∈ N e → z ∈ Zs S s t → Pair a b c d e z := by
      intro z hz hzZ
      by_cases hzK : z ∈ K
      swap
      · exact H.offK he hzZ heK hzK hz
      by_contra hno
      rcases H.cov2 he heK hzK hz hno with ⟨w, hw, -, e'⟩ | ⟨v, hvZ, hvK, hve, hp, hev, hzv⟩
      · exact heu (e'.symm.trans (hall w hw))
      · have hvz : ¬ Pair a b c d v z := by
          intro hp'
          have := H.partner_unique hp hp' hve (fun e' => hvK (e' ▸ hzK))
          exact H.loopZ he (this ▸ hz)
        rcases H.cov2 hvZ hvK hzK hzv hvz with ⟨w, hw, -, e'⟩ | ⟨v', hv'Z, hv'K, hv'v, hp', hvv', -⟩
        · have : v = u := e'.symm.trans (hall w hw)
          exact (hns e).1 (this ▸ hp)
        · have : e = v' := H.partner_unique hp (pair_symm hp') hve (Ne.symm hv'v)
          subst this
          exact H.n3 hvK heK hp hve hev hvv'
    exact hne (H.partner_unique (cls z1 h1 hz1) (cls z2 h2 hz2) (fun e' => H.loopZ he (e' ▸ h1))
      (fun e' => H.loopZ he (e' ▸ h2)))
  have haK := spK a H.aZ (by simp)
  have hbK := spK b H.bZ (by simp)
  have hcK := spK c H.cZ (by simp)
  have hdK := spK d H.dZ (by simp)

  have cov : ∀ k ∈ K, ¬ Pair a b c d k (nx k) → k ∈ N u ∧ nx k ∈ N u := by
    intro k hk hno
    obtain ⟨v, hvZ, hvK, hkv, hnv⟩ := H.cov3 hk hno
    have hvns : ∀ y, ¬ Pair a b c d v y ∧ ¬ Pair a b c d y v := by
      have hv4 : ¬ (v = a ∨ v = b ∨ v = c ∨ v = d) := fun e' => hvK (spK v hvZ e')
      simp only [not_or] at hv4
      intro y
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> tauto
    have : v = u := (H.nonspecial_all hvZ hvK hvns k0 hk0).symm.trans (hall k0 hk0)
    exact this ▸ ⟨hkv, hnv⟩

  obtain ⟨m, hmK, hmu⟩ : ∃ m ∈ K, m ∉ N u := by
    by_contra hcon
    push Not at hcon
    exact H.h.four (H.h.Zmem.1 hu).2.2 (hcon a haK) (hcon b hbK) (hcon c hcK) (hcon d hdK) H.ab H.cd H.ac H.ad
      H.bc H.bd
  have hp1 : Pair a b c d m (nx m) := by
    by_contra hno
    exact hmu (cov m hmK hno).1
  obtain ⟨j, hjK, hjm⟩ := H.pred hmK
  have hp2 : Pair a b c d j m := by
    by_contra hno
    exact hmu (hjm ▸ (cov j hjK (hjm.symm ▸ hno)).2)
  have hmn : m ≠ nx m := fun e' => H.loopZ (H.kZ hmK) (by
    have := H.nxN hmK
    rwa [← e'] at this)
  have hmj : m ≠ j := fun e' => H.loopZ (H.kZ hjK) (by
    have := H.nxN hjK
    rw [hjm] at this
    exact e' ▸ this)
  have hnj : nx m = j := H.partner_unique hp1 (pair_symm hp2) hmn hmj
  have hK2 : ({m, j} : Finset V) = K := by
    apply H.hK.min
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    · exact ⟨m, by simp⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨nx v, H.nxN hmK, by simp [hnj]⟩
      · exact ⟨nx v, H.nxN hjK, by simp [hjm]⟩
  have hsub : ({a, b, c} : Finset V) ⊆ K := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hc3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using H.bc
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨H.ab, H.ac⟩
  have hc2 : K.card ≤ 2 := by
    rw [← hK2]; exact (Finset.card_insert_le _ _).trans (by simp)
  have := Finset.card_le_card hsub
  omega

theorem symm (H : NK0 S N s t a b c d K nx sp) : NK0 S N t s c d a b K nx sp := by
  refine ⟨H.toNK.symm, H.cd, H.ac.symm, H.bc.symm, H.ad.symm, H.bd.symm, H.ab, ?_, ?_, ?_, ?_⟩ <;>
    rw [Zs_comm]
  · exact H.cZ
  · exact H.dZ
  · exact H.aZ
  · exact H.bZ

theorem swap (H : NK0 S N s t a b c d K nx sp) : NK0 S N s t b a c d K nx sp :=
  ⟨H.toNK.swap, H.ab.symm, H.bc, H.bd, H.ac, H.ad, H.cd, H.bZ, H.aZ, H.cZ, H.dZ⟩

theorem sp_special (H : NK0 S N s t a b c d K nx sp) {k : V} (hk : k ∈ K) :
    sp k = a ∨ sp k = b ∨ sp k = c ∨ sp k = d :=
  H.special_off (H.form k hk).2.1 (H.form k hk).2.2.1

theorem pp_aux (H : NK0 S N s t a b c d K nx sp) (haK : a ∉ K) (hbK : b ∉ K) (hcK : c ∈ K) (hdK : d ∈ K)
    (hspare : ∀ k ∈ K, sp k = a ∨ sp k = b) (hab : b ∈ N a) : ∀ k ∈ K, k = c ∨ k = d := by
  classical
  have hba : a ∉ N b := fun e => H.n3ab haK hbK hab e
  have pa : ∀ v, Pair a b c d v a → v ≠ a → v = b := by
    intro v hp hv
    rcases H.pair_cases hp hv with ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact absurd e H.ab
    · exact e
    · exact absurd e H.ad
    · exact absurd e H.ac
  have pb : ∀ v, Pair a b c d v b → v ≠ b → v = a := by
    intro v hp hv
    rcases H.pair_cases hp hv with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact e
    · exact absurd e.symm H.ab
    · exact absurd e H.bd
    · exact absurd e H.bc
  have npa : ∀ k ∈ K, ¬ Pair a b c d k a := fun k hk hp => hbK (pa k hp (fun e => haK (e ▸ hk)) ▸ hk)
  have npb : ∀ k ∈ K, ¬ Pair a b c d k b := fun k hk hp => haK (pb k hp (fun e => hbK (e ▸ hk)) ▸ hk)

  have hWa : ∀ k ∈ K, sp k = a := by
    let W : Finset V := K.filter (fun w => sp w = a)
    have hW : ∀ w, w ∈ W ↔ w ∈ K ∧ sp w = a := fun w => by simp [W]
    have hne : W.Nonempty := by
      obtain ⟨z, hz, hzK⟩ := H.toK H.aZ haK
      rcases H.cov2 H.aZ haK hzK hz (fun hp => npa z hzK (pair_symm hp)) with ⟨w, hw, -, e⟩ | ⟨v, -, -, hva, hp, hav, -⟩
      · exact ⟨w, (hW w).2 ⟨hw, e⟩⟩
      · exact absurd (pa v hp hva ▸ hav) hba
    have hWK : W = K := by
      refine H.all_of_pred W (Finset.filter_subset _ _) hne ?_
      intro w hw
      obtain ⟨hwK, e⟩ := (hW w).1 hw
      rcases H.cov1 hwK (by rw [e]; exact npa w hwK) with ⟨v, hv, e1, e2⟩ | ⟨v, -, -, hva, hp, hav, -⟩
      · exact ⟨v, (hW v).2 ⟨hv, e2.trans e⟩, e1⟩
      · rw [e] at hp hva hav
        exact absurd (pa v hp hva ▸ hav) hba
    intro k hk
    exact ((hW k).1 (hWK ▸ hk)).2

  have hb : ∀ z, z ∈ N b → z ∈ Zs S s t → z ∈ K ∧ z ∈ N a := by
    intro z hz hzZ
    have hzK : z ∈ K := by
      by_contra hzK
      have hp := H.offK H.bZ hzZ hbK hzK hz
      exact hba (pb z (pair_symm hp) (fun e => H.loopZ H.bZ (e ▸ hz)) ▸ hz)
    refine ⟨hzK, ?_⟩
    rcases H.cov2 H.bZ hbK hzK hz (fun hp => npb z hzK (pair_symm hp)) with ⟨w, hw, -, e⟩ | ⟨v, -, -, hvb, hp, -, hzv⟩
    · exact absurd ((hWa w hw).symm.trans e) H.ab
    · exact pb v hp hvb ▸ hzv
  obtain ⟨z1, h1, z2, h2, hne, hz1, hz2⟩ := H.two H.bZ
  obtain ⟨hz1K, hz1a⟩ := hb z1 h1 hz1
  obtain ⟨hz2K, hz2a⟩ := hb z2 h2 hz2
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_13
  have hNa : ∀ w ∈ N a, w = b ∨ w = z1 ∨ w = z2 := by
    intro w hw
    by_contra hcon
    simp only [not_or] at hcon
    exact H.h.four (H.h.Zmem.1 H.aZ).2.2 hab hw hz1a hz2a (Ne.symm hcon.1) hne (fun e => hbK (e ▸ hz1K))
      (fun e => hbK (e ▸ hz2K)) hcon.2.1 hcon.2.2

  have cov : ∀ k ∈ K, ¬ Pair a b c d k (nx k) → (k = z1 ∨ k = z2) ∧ (nx k = z1 ∨ nx k = z2) := by
    intro k hk hno
    obtain ⟨v, hvZ, hvK, hkv, hnv⟩ := H.cov3 hk hno
    have hnK := (H.form k hk).1
    have inA : ∀ x, x ∈ K → x ∈ N v → x = z1 ∨ x = z2 := by
      intro x hxK hxv
      have hxa : x ∈ N a := by
        rcases H.special_off hvZ hvK with rfl | rfl | rfl | rfl
        · exact hxv
        · exact (hb x hxv (H.kZ hxK)).2
        · exact absurd hcK hvK
        · exact absurd hdK hvK
      exact (hNa x hxa).resolve_left (fun e => hbK (e ▸ hxK))
    exact ⟨inA k hk hkv, inA (nx k) hnK hnv⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hmK, hmc, hmd⟩ := hcon
  have hmns : ∀ y, ¬ Pair a b c d m y ∧ ¬ Pair a b c d y m := by
    have h1 : m ≠ a := fun e => haK (e ▸ hmK)
    have h2 : m ≠ b := fun e => hbK (e ▸ hmK)
    intro y
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> tauto
  obtain ⟨j, hjK, hjm⟩ := H.pred hmK
  have c1 := cov m hmK (hmns _).1
  have c2 := cov j hjK (by rw [hjm]; exact (hmns _).2)
  rw [hjm] at c2
  have hmn : nx m ≠ m := fun e => H.loopZ (H.kZ hmK) (by
    have := H.nxN hmK
    rwa [e] at this)
  have hjm' : j ≠ m := fun e => hmn (by rw [← e] at hjm ⊢; exact hjm)

  have hK2 : ({z1, z2} : Finset V) = K := by
    apply H.hK.min
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    · exact ⟨z1, by simp⟩
    · have hmj : nx m = j := by
        rcases c1.1 with e1 | e1 <;> rcases c1.2 with e2 | e2 <;> rcases c2.1 with e3 | e3
        all_goals first
          | exact absurd (e2.trans e1.symm) hmn
          | exact absurd (e3.trans e1.symm) hjm'
          | exact e2.trans e3.symm
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have hvmj : v = m ∨ v = j := by
        rcases hv with rfl | rfl <;> rcases c1.1 with e1 | e1 <;> rcases c2.1 with e3 | e3
        all_goals first
          | exact Or.inl e1.symm
          | exact Or.inr e3.symm
          | exact absurd (e3.trans e1.symm) hjm'
      rcases hvmj with rfl | rfl
      · refine ⟨nx v, H.nxN hmK, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact c1.2
      · refine ⟨nx v, H.nxN hjK, ?_⟩
        rw [hjm]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact c1.1
  have hc' : c = z1 ∨ c = z2 := by
    have := hK2 ▸ hcK
    simpa using this
  have hm' : m = z1 ∨ m = z2 := c1.1
  have hd' : d = z1 ∨ d = z2 := by
    have := hK2 ▸ hdK
    simpa using this
  rcases hc' with e1 | e1 <;> rcases hd' with e2 | e2 <;> rcases hm' with e3 | e3
  all_goals first
    | exact H.cd (e1.trans e2.symm)
    | exact hmc (e3.trans e1.symm)
    | exact hmd (e3.trans e2.symm)

private theorem wm__gh_jkivilin_36545d7c_13 : True := trivial

theorem spare_back (H : NK0 S N s t a b c d K nx sp) {w : V} (hw : w ∈ K) (hno : ¬ Pair a b c d w (sp w)) :
    ∃ v ∈ K, nx v = w ∧ (sp v = sp w ∨ (sp v ∉ K ∧ sp v ≠ sp w ∧ Pair a b c d (sp v) (sp w) ∧ sp w ∈ N (sp v))) := by
  have hpK := (H.form w hw).2.2.1
  rcases H.cov1 hw hno with ⟨v, hv, e1, e2⟩ | ⟨q, hqZ, hqK, hqp, hp, hpq, hwq⟩
  · exact ⟨v, hv, e1, Or.inl e2⟩
  · have hqw : ¬ Pair a b c d q w := by
      intro hp'
      have := H.partner_unique hp hp' hqp (fun e => hqK (e ▸ hw))
      exact hpK (by rw [this]; exact hw)
    rcases H.cov2 hqZ hqK hw hwq hqw with ⟨v, hv, e1, e2⟩ | ⟨q', -, hq'K, hq'q, hp', hqq', -⟩
    · exact ⟨v, hv, e1, Or.inr (e2 ▸ ⟨hqK, hqp, hp, hpq⟩)⟩
    · have : sp w = q' := H.partner_unique hp (pair_symm hp') hqp (Ne.symm hq'q)
      exact absurd hpq (fun h1 => H.n3 hqK hq'K (pair_symm hp') (Ne.symm hq'q) (this ▸ h1) hqq')

theorem point_back (H : NK0 S N s t a b c d K nx sp) {p k : V} (hp : p ∈ Zs S s t) (hpK : p ∉ K) (hk : k ∈ K)
    (hpk : k ∈ N p) (hno : ¬ Pair a b c d p k) :
    ∃ w ∈ K, nx w = k ∧ (sp w = p ∨ (sp w ∉ K ∧ sp w ≠ p ∧ Pair a b c d (sp w) p ∧ p ∈ N (sp w) ∧ k ∈ N (sp w))) := by
  rcases H.cov2 hp hpK hk hpk hno with ⟨w, hw, e1, e2⟩ | ⟨q, hqZ, hqK, hqp, hpr, hpq, hkq⟩
  · exact ⟨w, hw, e1, Or.inl e2⟩
  · have hqk : ¬ Pair a b c d q k := by
      intro hp'
      have := H.partner_unique hpr hp' hqp (fun e => hqK (e ▸ hk))
      exact hpK (this ▸ hk)
    rcases H.cov2 hqZ hqK hk hkq hqk with ⟨w, hw, e1, e2⟩ | ⟨q', -, hq'K, hq'q, hp', hqq', -⟩
    · exact ⟨w, hw, e1, Or.inr (e2 ▸ ⟨hqK, hqp, hpr, hpq, hkq⟩)⟩
    · have : p = q' := H.partner_unique hpr (pair_symm hp') hqp (Ne.symm hq'q)
      exact absurd hpq (fun h1 => H.n3 hqK hq'K (pair_symm hp') (Ne.symm hq'q) (this ▸ h1) hqq')

theorem pa (H : NK0 S N s t a b c d K nx sp) {v : V} (hp : Pair a b c d v a) (hv : v ≠ a) : v = b := by
  rcases H.pair_cases hp hv with ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · exact absurd e H.ab
  · exact e
  · exact absurd e H.ad
  · exact absurd e H.ac

theorem pb (H : NK0 S N s t a b c d K nx sp) {v : V} (hp : Pair a b c d v b) (hv : v ≠ b) : v = a :=
  H.swap.pa (by unfold Pair at hp ⊢; tauto) hv

theorem pc (H : NK0 S N s t a b c d K nx sp) {v : V} (hp : Pair a b c d v c) (hv : v ≠ c) : v = d :=
  H.symm.pa (by unfold Pair at hp ⊢; tauto) hv

theorem pd (H : NK0 S N s t a b c d K nx sp) {v : V} (hp : Pair a b c d v d) (hv : v ≠ d) : v = c :=
  H.symm.pb (by unfold Pair at hp ⊢; tauto) hv

theorem pp (H : NK0 S N s t a b c d K nx sp) (haK : a ∉ K) (hbK : b ∉ K) : ∀ k ∈ K, k = c ∨ k = d := by
  classical
  have npa : ∀ k ∈ K, ¬ Pair a b c d k a := fun k hk hp => hbK (H.pa hp (fun e => haK (e ▸ hk)) ▸ hk)
  have npb : ∀ k ∈ K, ¬ Pair a b c d k b := fun k hk hp => haK (H.pb hp (fun e => hbK (e ▸ hk)) ▸ hk)

  have hspare : ∀ k ∈ K, sp k = a ∨ sp k = b := by
    let W : Finset V := K.filter (fun w => sp w = a ∨ sp w = b)
    have hW : ∀ w, w ∈ W ↔ w ∈ K ∧ (sp w = a ∨ sp w = b) := fun w => by simp [W]
    have hne : W.Nonempty := by
      obtain ⟨z, hz, hzK⟩ := H.toK H.aZ haK
      obtain ⟨w, hw, -, e | ⟨-, hne, hp, -⟩⟩ := H.point_back H.aZ haK hzK hz (fun hp => npa z hzK (pair_symm hp))
      · exact ⟨w, (hW w).2 ⟨hw, Or.inl e⟩⟩
      · exact ⟨w, (hW w).2 ⟨hw, Or.inr (H.pa hp hne)⟩⟩
    have hWK : W = K := by
      refine H.all_of_pred W (Finset.filter_subset _ _) hne ?_
      intro w hw
      obtain ⟨hwK, e⟩ := (hW w).1 hw
      have hno : ¬ Pair a b c d w (sp w) := by
        rcases e with e | e <;> rw [e]
        · exact npa w hwK
        · exact npb w hwK
      obtain ⟨v, hv, e1, e2 | ⟨-, hne', hp, -⟩⟩ := H.spare_back hwK hno
      · exact ⟨v, (hW v).2 ⟨hv, e2 ▸ e⟩, e1⟩
      · refine ⟨v, (hW v).2 ⟨hv, ?_⟩, e1⟩
        rcases e with e | e <;> rw [e] at hp hne'
        · exact Or.inr (H.pa hp hne')
        · exact Or.inl (H.pb hp hne')
    intro k hk
    exact ((hW k).1 (hWK ▸ hk)).2

  have onK : ∀ e e', e ∈ Zs S s t → (∀ v, Pair a b c d v e → v ≠ e → v = e') → e ≠ a → e ≠ b → e' ≠ a → e' ≠ b →
      e ∈ K := by
    intro e e' he hpe hea heb he'a he'b
    by_contra heK
    obtain ⟨z1, h1, z2, h2, hne, hz1, hz2⟩ := H.two he
    have cls : ∀ z, z ∈ N e → z ∈ Zs S s t → z = e' := by
      intro z hz hzZ
      have hze : z ≠ e := fun e'' => H.loopZ he (e'' ▸ hz)
      by_cases hzK : z ∈ K
      swap
      · exact hpe z (pair_symm (H.offK he hzZ heK hzK hz)) hze
      by_contra hze'
      have hno : ¬ Pair a b c d e z := fun hp => hze' (hpe z (pair_symm hp) hze)
      obtain ⟨w, hw, -, e1 | ⟨-, hne', hp, -⟩⟩ := H.point_back he heK hzK hz hno
      · rcases hspare w hw with e2 | e2
        · exact hea (e1.symm.trans e2)
        · exact heb (e1.symm.trans e2)
      · have := hpe _ hp hne'
        rcases hspare w hw with e2 | e2
        · exact he'a (this.symm.trans e2)
        · exact he'b (this.symm.trans e2)
    exact hne ((cls z1 h1 hz1).trans (cls z2 h2 hz2).symm)
  have hcK : c ∈ K := onK c d H.cZ (fun v hp hv => H.pc hp hv) H.ac.symm H.bc.symm H.ad.symm H.bd.symm
  have hdK : d ∈ K := onK d c H.dZ (fun v hp hv => H.pd hp hv) H.ad.symm H.bd.symm H.ac.symm H.bc.symm

  by_cases hab : b ∈ N a
  · exact H.pp_aux haK hbK hcK hdK hspare hab
  by_cases hba : a ∈ N b
  · exact H.swap.pp_aux hbK haK hcK hdK (fun k hk => (hspare k hk).symm) hba
  exfalso

  have allp : ∀ p q, (p = a ∧ q = b) ∨ (p = b ∧ q = a) → p ∉ N q → (∃ k ∈ K, sp k = p) → ∀ k ∈ K, sp k = p := by
    intro p q hpq hnq ⟨k0, hk0, e0⟩
    let W : Finset V := K.filter (fun w => sp w = p)
    have hW : ∀ w, w ∈ W ↔ w ∈ K ∧ sp w = p := fun w => by simp [W]
    have hWK : W = K := by
      refine H.all_of_pred W (Finset.filter_subset _ _) ⟨k0, (hW k0).2 ⟨hk0, e0⟩⟩ ?_
      intro w hw
      obtain ⟨hwK, e⟩ := (hW w).1 hw
      have hno : ¬ Pair a b c d w (sp w) := by
        rw [e]
        rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact npa w hwK
        · exact npb w hwK
      obtain ⟨v, hv, e1, e2 | ⟨-, hne', hp, hin⟩⟩ := H.spare_back hwK hno
      · exact ⟨v, (hW v).2 ⟨hv, e2.trans e⟩, e1⟩
      · rw [e] at hp hne' hin
        exfalso
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnq (H.pa hp hne' ▸ hin)
        · exact hnq (H.pb hp hne' ▸ hin)
    intro k hk
    exact ((hW k).1 (hWK ▸ hk)).2
  have stuck : ∀ p q, p ∈ Zs S s t → p ∉ K → (∀ v, Pair a b c d v p → v ≠ p → v = q) → p ∉ N q →
      (∀ k ∈ K, sp k ≠ p) → (∀ k ∈ K, ¬ Pair a b c d k p) → False := by
    intro p q hp hpK hpart hnq hsp hnp
    obtain ⟨z, hz, hzK⟩ := H.toK hp hpK
    obtain ⟨w, hw, -, e | ⟨-, hne', hpr, hin, -⟩⟩ := H.point_back hp hpK hzK hz (fun hp' => hnp z hzK (pair_symm hp'))
    · exact hsp w hw e
    · exact hnq (hpart _ hpr hne' ▸ hin)
  obtain ⟨k0, hk0⟩ := H.hK.ne
  rcases hspare k0 hk0 with e | e
  · have hall := allp a b (Or.inl ⟨rfl, rfl⟩) hba ⟨k0, hk0, e⟩
    exact stuck b a H.bZ hbK (fun v hp hv => H.pb hp hv) hab (fun k hk e' => H.ab ((hall k hk).symm.trans e')) npb
  · have hall := allp b a (Or.inr ⟨rfl, rfl⟩) hab ⟨k0, hk0, e⟩
    exact stuck a b H.aZ haK (fun v hp hv => H.pa hp hv) hba (fun k hk e' => H.ab (e'.symm.trans (hall k hk))) npa

theorem two_cycle (H : NK0 S N s t a b c d K nx sp) {x j : V} (hx : x ∈ K) (hj : j ∈ K) (hjx : nx j = x)
    (hp1 : Pair a b c d x (nx x)) (hp2 : Pair a b c d j x) : ∀ k ∈ K, k = x ∨ k = j := by
  classical
  have hxn : x ≠ nx x := fun e' => H.loopZ (H.kZ hx) (by
    have := H.nxN hx
    rwa [← e'] at this)
  have hxj : x ≠ j := fun e' => H.loopZ (H.kZ hj) (by
    have := H.nxN hj
    rw [hjx] at this
    exact e' ▸ this)
  have hnj : nx x = j := H.partner_unique hp1 (pair_symm hp2) hxn hxj
  have hK2 : ({x, j} : Finset V) = K := by
    apply H.hK.min
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    · exact ⟨x, by simp⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨nx v, H.nxN hx, by simp [hnj]⟩
      · exact ⟨nx v, H.nxN hj, by simp [hjx]⟩
  intro k hk
  have := hK2 ▸ hk
  simpa using this

theorem one_off (H : NK0 S N s t a b c d K nx sp) (haK : a ∉ K) (hbK : b ∈ K) (hcK : c ∈ K) (hdK : d ∈ K) :
    ∀ k ∈ K, k = b ∨ k = c ∨ k = d := by
  classical
  have offa : ∀ v, v ∈ Zs S s t → v ∉ K → v = a := by
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_14
    intro v hvZ hvK
    rcases H.special_off hvZ hvK with e | e | e | e
    · exact e
    · exact absurd (e ▸ hbK) hvK
    · exact absurd (e ▸ hcK) hvK
    · exact absurd (e ▸ hdK) hvK
  have cov : ∀ k ∈ K, ¬ Pair a b c d k (nx k) → k ∈ N a ∧ nx k ∈ N a := by
    intro k hk hno
    obtain ⟨v, hvZ, hvK, hkv, hnv⟩ := H.cov3 hk hno
    exact offa v hvZ hvK ▸ ⟨hkv, hnv⟩
  intro m hm
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨x, hxK, hxa⟩ : ∃ x ∈ K, x ∉ N a := by
    by_contra hall
    push Not at hall
    exact H.h.four (H.h.Zmem.1 H.aZ).2.2 (hall b hbK) (hall c hcK) (hall d hdK) (hall m hm) H.bc
      (fun e => hcon.2.2 e.symm) H.bd (fun e => hcon.1 e.symm) H.cd (fun e => hcon.2.1 e.symm)
  have hp1 : Pair a b c d x (nx x) := by
    by_contra hno
    exact hxa (cov x hxK hno).1
  obtain ⟨j, hjK, hjx⟩ := H.pred hxK
  have hp2 : Pair a b c d j x := by
    by_contra hno
    exact hxa (hjx ▸ (cov j hjK (hjx.symm ▸ hno)).2)
  have h2 := H.two_cycle hxK hjK hjx hp1 hp2
  rcases h2 b hbK with e1 | e1 <;> rcases h2 c hcK with e2 | e2 <;> rcases h2 d hdK with e3 | e3
  all_goals first
    | exact H.bc (e1.trans e2.symm)
    | exact H.bd (e1.trans e3.symm)
    | exact H.cd (e2.trans e3.symm)

private theorem wm__gh_jkivilin_36545d7c_14 : True := trivial

theorem n2kill (H : NK0 S N s t a b c d K nx sp) {x y z : V} (X : Set V) (ho : OrdArc S N s t a b c d x y)
    (hx : x ∈ X) (hy : y ∈ X) (hX : TwoClosed N (Zs S s t) X) (hz : z ∈ Zs S s t) (hzX : z ∉ X) : False := by
  refine hzX (Cl.inside hX ?_ (H.hN.2 x y ho z hz))
  rintro v (rfl | rfl) <;> assumption

theorem two_off_core (H : NK0 S N s t a b c d K nx sp) {v u vb ub : V}
    (hvZ : v ∈ Zs S s t) (hvK : v ∉ K) (huZ : u ∈ Zs S s t) (huK : u ∉ K) (hvu : v ≠ u)
    (hvbK : vb ∈ K) (hubK : ub ∈ K) (hvbub : vb ≠ ub)
    (hP : ∀ x ∈ Zs S s t, x ∉ K → x = v ∨ x = u)
    (Fv : ∀ k ∈ K, k ∈ N v → k ≠ vb → ∃ w ∈ K, nx w = k ∧ sp w = v)
    (Fu : ∀ k ∈ K, k ∈ N u → k ≠ ub → ∃ w ∈ K, nx w = k ∧ sp w = u)
    (Gu : ∀ w ∈ K, sp w = u → w ≠ ub → ∃ x ∈ K, nx x = w ∧ sp x = u)
    (hnuv : v ∉ N u)
    (cov : ∀ k ∈ K, ∃ w, (w = v ∨ w = u) ∧ k ∈ N w ∧ nx k ∈ N w)
    {j m : V} (hj : j ∈ K) (hjm : nx j = m) (hm : m ∈ K) (hmvb : m ≠ vb) (hmub : m ≠ ub) (hsj : sp j = v)
    (hord : OrdArc S N s t a b c d j m) : False := by
  classical
  have inj := H.nx_inj
  have predU : ∀ {w k x}, w ∈ K → x ∈ K → nx w = k → nx x = k → w = x := fun hw hx e1 e2 =>
    inj hw hx (e1.trans e2.symm)
  have noloop : ∀ {k}, k ∈ K → nx k ≠ k := fun {k} hk e => H.loopZ (H.kZ hk) (by
    have := H.nxN hk
    rwa [e] at this)

  have hum : m ∉ N u := by
    intro h
    obtain ⟨w, hw, e1, e2⟩ := Fu m hm h hmub
    exact hvu ((predU hw hj e1 hjm ▸ e2).symm.trans hsj |>.symm)

  obtain ⟨w1, hw1, hjw1, hmw1⟩ := cov j hj
  rw [hjm] at hmw1
  have hvj : j ∈ N v := by
    rcases hw1 with rfl | rfl
    · exact hjw1
    · exact absurd hmw1 hum
  have hvm : m ∈ N v := by
    rcases hw1 with rfl | rfl
    · exact hmw1
    · exact absurd hmw1 hum
  obtain ⟨w2, hw2, hmw2, hlw2⟩ := cov m hm
  have hlK := (H.form m hm).1
  have hvl : nx m ∈ N v := by
    rcases hw2 with rfl | rfl
    · exact hlw2
    · exact absurd hmw2 hum
  have hjm' : j ≠ m := fun e => noloop hj (hjm.trans e.symm)
  have hml : m ≠ nx m := fun e => noloop hm e.symm

  have hjl : j ≠ nx m := by
    intro e
    have hK2 : ({j, m} : Finset V) = K := by
      apply H.hK.min
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · exact ⟨j, by simp⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨nx x, H.nxN hj, by simp [hjm]⟩
        · exact ⟨nx x, H.nxN hm, by simp [← e]⟩
    have h1 : vb = j ∨ vb = m := by
      have : vb ∈ ({j, m} : Finset V) := by rw [hK2]; exact hvbK
      simpa using this
    have h2 : ub = j ∨ ub = m := by
      have : ub ∈ ({j, m} : Finset V) := by rw [hK2]; exact hubK
      simpa using this
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
    · exact hvbub (e1.trans e2.symm)
    · exact hmub e2.symm
    · exact hmvb e1.symm
    · exact hmvb e1.symm
  have hNv : ∀ w ∈ N v, w = j ∨ w = m ∨ w = nx m := by
    intro w hw
    by_contra hcon
    simp only [not_or] at hcon
    exact H.h.four (H.h.Zmem.1 hvZ).2.2 hvj hvm hvl hw hjm' (Ne.symm hcon.2.2) hjl (Ne.symm hcon.1) hml
      (Ne.symm hcon.2.1)
  obtain ⟨i, hiK, hij⟩ := H.pred hj
  have hl'K := (H.form (nx m) hlK).1
  have hordK : ∀ z, z ∈ Zs S s t → z ∉ K → z = u ∨ z = v := fun z hz hzK => (hP z hz hzK).symm

  have kill : (∀ z ∈ K, z ≠ j → z ≠ m → sp z = u ∧ nx z ≠ m) → (∀ w ∈ N u, w ≠ m ∧ w ≠ v) →
      (∃ z ∈ K, z ≠ j ∧ z ≠ m) → False := by
    intro hKz hNu ⟨z0, hz0K, hz0j, hz0m⟩
    refine H.n2kill ({j, m, v} : Set V) hord (by simp) (by simp) ⟨?_, ?_⟩ (H.kZ hz0K) (by
      rintro (e | e | e)
      · exact hz0j e
      · exact hz0m e
      · exact hvK (e ▸ hz0K))
    · rintro x (rfl | rfl | rfl)
      · exact H.kZ hj
      · exact H.kZ hm
      · exact hvZ
    · intro z hz y hy y' hy' hne hyX hy'X
      by_contra hzX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzX
      by_cases hzK : z ∈ K
      · obtain ⟨hsz, hnz⟩ := hKz z hzK hzX.1 hzX.2.1
        have inX : ∀ w, w ∈ N z → w ∈ ({j, m, v} : Set V) → w = j := by
          intro w hw hwX
          rcases hwX with e | e | e
          · exact e
          · exfalso
            have hwZ : w ∈ Zs S s t := e ▸ H.kZ hm
            rcases H.outZ hzK hw hwZ with e' | e'
            · exact hnz (e'.symm.trans e)
            · exact huK (by rw [← hsz, ← e', e]; exact hm)
          · exfalso
            have hwZ : w ∈ Zs S s t := e ▸ hvZ
            rcases H.outZ hzK hw hwZ with e' | e'
            · exact hvK (by rw [← e, e']; exact (H.form z hzK).1)
            · exact hvu (e.symm.trans (e'.trans hsz))
        exact hne ((inX y hy hyX).trans (inX y' hy' hy'X).symm)
      · have hzu : z = u := (hP z hz hzK).resolve_left hzX.2.2
        rw [hzu] at hy hy'
        have inX : ∀ w, w ∈ N u → w ∈ ({j, m, v} : Set V) → w = j := by
          intro w hw hwX
          rcases hwX with e | e | e
          · exact e
          · exact absurd e (hNu w hw).1
          · exact absurd e (hNu w hw).2
        exact hne ((inX y hy hyX).trans (inX y' hy' hy'X).symm)
  by_cases hA : nx (nx m) = j
  ·
    have hK3 : ∀ k ∈ K, k = j ∨ k = m ∨ k = nx m := by
      have hK3' : ({j, m, nx m} : Finset V) = K := by
        apply H.hK.min
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · exact ⟨j, by simp⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨nx x, H.nxN hj, by simp [hjm]⟩
          · exact ⟨nx x, H.nxN hm, by simp⟩
          · exact ⟨nx (nx m), H.nxN hlK, by simp [hA]⟩
      intro k hk
      have : k ∈ ({j, m, nx m} : Finset V) := by rw [hK3']; exact hk
      simpa using this

    have huout : ∀ y ∈ N u, y ∈ Zs S s t → y = j ∨ y = nx m := by
      intro y hy hyZ
      by_cases hyK : y ∈ K
      · rcases hK3 y hyK with e | e | e
        · exact Or.inl e
        · exact absurd (e ▸ hy) hum
        · exact Or.inr e
      · exfalso
        rcases hP y hyZ hyK with e | e
        · exact hnuv (e ▸ hy)
        · exact H.loopZ huZ (e ▸ hy)
    obtain ⟨y1, h1, y2, h2, hne, hy1, hy2⟩ := H.two huZ
    have huj : j ∈ N u := by
      rcases huout y1 h1 hy1 with e1 | e1 <;> rcases huout y2 h2 hy2 with e2 | e2
      · exact e1 ▸ h1
      · exact e1 ▸ h1
      · exact e2 ▸ h2
      · exact absurd (e1.trans e2.symm) hne
    have hul : nx m ∈ N u := by
      rcases huout y1 h1 hy1 with e1 | e1 <;> rcases huout y2 h2 hy2 with e2 | e2
      · exact absurd (e1.trans e2.symm) hne
      · exact e2 ▸ h2
      · exact e1 ▸ h1
      · exact e1 ▸ h1
    have hvb' : vb = j ∨ vb = nx m := by
      rcases hK3 vb hvbK with e | e | e
      · exact Or.inl e
      · exact absurd e.symm hmvb
      · exact Or.inr e
    have hub' : ub = j ∨ ub = nx m := by
      rcases hK3 ub hubK with e | e | e
      · exact Or.inl e
      · exact absurd e.symm hmub
      · exact Or.inr e
    rcases hvb' with e1 | e1 <;> rcases hub' with e2 | e2
    · exact hvbub (e1.trans e2.symm)
    ·
      have hspl : sp (nx m) = u := by
        obtain ⟨w, hw, e3, e4⟩ := Fu j hj huj (fun e => hjl (e.trans e2))
        exact predU hw hlK e3 hA ▸ e4
      refine kill ?_ ?_ ⟨nx m, hlK, Ne.symm hjl, Ne.symm hml⟩
      · intro z hzK hzj hzm
        have : z = nx m := by
          rcases hK3 z hzK with e | e | e
          · exact absurd e hzj
          · exact absurd e hzm
          · exact e
        subst this
        exact ⟨hspl, fun e => hjm' (hA.symm.trans e)⟩
      · intro w hw
        exact ⟨fun e => hum (e ▸ hw), fun e => hnuv (e ▸ hw)⟩
    ·
      have hspm : sp m = u := by
        obtain ⟨w, hw, e3, e4⟩ := Fu (nx m) hlK hul (fun e => hjl (e2.symm.trans e.symm))
        exact predU hw hm e3 rfl ▸ e4
      obtain ⟨x, hx, e3, e4⟩ := Gu m hm hspm hmub
      exact hvu ((predU hx hj e3 hjm ▸ e4).symm.trans hsj |>.symm)
    · exact hvbub (e1.trans e2.symm)
  ·
    have hl'N : nx (nx m) ∉ N v := by
      intro h
      rcases hNv _ h with e | e | e
      · exact hA e
      · exact hjl (inj hj hlK (hjm.trans e.symm))
      · exact noloop hlK e
    have hiN : i ∉ N v := by
      intro h
      rcases hNv _ h with e | e | e
      · exact noloop hj (e ▸ hij)
      · exact hjl ((e ▸ hij).symm)
      · exact hA (e ▸ hij)
    obtain ⟨w3, hw3, hlw3, hl'w3⟩ := cov (nx m) hlK
    have hw3u : w3 = u := hw3.resolve_left (fun e => hl'N (e ▸ hl'w3))
    rw [hw3u] at hlw3 hl'w3
    obtain ⟨w4, hw4, hiw4, hjw4⟩ := cov i hiK
    rw [hij] at hjw4
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_15
    have hw4u : w4 = u := hw4.resolve_left (fun e => hiN (e ▸ hiw4))
    rw [hw4u] at hiw4 hjw4
    have him : i ≠ m := fun e => hjl (by rw [← e, hij])
    have hil : i ≠ nx m := fun e => hA (e ▸ hij)
    have hij' : i ≠ j := fun e => noloop hj (e ▸ hij)
    have hl'i : nx (nx m) = i := by
      by_contra hne
      exact H.h.four (H.h.Zmem.1 huZ).2.2 hlw3 hl'w3 hiw4 hjw4 (fun e => noloop hlK e.symm) hij'
        (Ne.symm hil) (Ne.symm hjl) hne hA
    have hK4 : ∀ k ∈ K, k = i ∨ k = j ∨ k = m ∨ k = nx m := by
      have hK4' : ({i, j, m, nx m} : Finset V) = K := by
        apply H.hK.min
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · exact ⟨i, by simp⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨nx x, H.nxN hiK, by simp [hij]⟩
          · exact ⟨nx x, H.nxN hj, by simp [hjm]⟩
          · exact ⟨nx x, H.nxN hm, by simp⟩
          · exact ⟨nx (nx m), H.nxN hlK, by simp [hl'i]⟩
      intro k hk
      have : k ∈ ({i, j, m, nx m} : Finset V) := by rw [hK4']; exact hk
      simpa using this

    have hjsp : j = ub ∨ j = vb := by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨w, hw, e3, e4⟩ := Fu j hj hjw4 hcon.1
      obtain ⟨w', hw', e3', e4'⟩ := Fv j hj hvj hcon.2
      exact hvu ((predU hw' hw e3' e3 ▸ e4').symm.trans e4)
    have hlsp : nx m = ub ∨ nx m = vb := by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨w, hw, e3, e4⟩ := Fu (nx m) hlK hlw3 hcon.1
      obtain ⟨w', hw', e3', e4'⟩ := Fv (nx m) hlK hvl hcon.2
      exact hvu ((predU hw' hw e3' e3 ▸ e4').symm.trans e4)
    have hi_ub : i ≠ ub := by
      rcases hjsp with e1 | e1 <;> rcases hlsp with e2 | e2
      · exact absurd (e1.trans e2.symm) hjl
      · exact fun e => hij' (e.trans e1.symm)
      · exact fun e => hil (e.trans e2.symm)
      · exact absurd (e1.trans e2.symm) hjl
    have hspl : sp (nx m) = u := by
      obtain ⟨w, hw, e3, e4⟩ := Fu i hiK hiw4 hi_ub
      exact predU hw hlK e3 hl'i ▸ e4
    rcases hjsp with e1 | e1 <;> rcases hlsp with e2 | e2
    · exact hjl (e1.trans e2.symm)
    ·
      have hspm : sp m = u := by
        obtain ⟨w, hw, e3, e4⟩ := Fu (nx m) hlK hlw3 (fun e => hvbub (e2.symm.trans e))
        exact predU hw hm e3 rfl ▸ e4
      obtain ⟨x, hx, e3, e4⟩ := Gu m hm hspm hmub
      exact hvu ((predU hx hj e3 hjm ▸ e4).symm.trans hsj |>.symm)
    ·
      have hspi : sp i = u := by
        obtain ⟨w, hw, e3, e4⟩ := Fu j hj hjw4 (fun e => hvbub (e1.symm.trans e))
        exact predU hw hiK e3 hij ▸ e4
      refine kill ?_ ?_ ⟨nx m, hlK, Ne.symm hjl, Ne.symm hml⟩
      · intro z hzK hzj hzm
        rcases hK4 z hzK with e | e | e | e
        · subst e
          exact ⟨hspi, fun e' => hjm' (hij.symm.trans e')⟩
        · exact absurd e hzj
        · exact absurd e hzm
        · subst e
          exact ⟨hspl, fun e' => him (hl'i.symm.trans e')⟩
      · intro w hw
        exact ⟨fun e => hum (e ▸ hw), fun e => hnuv (e ▸ hw)⟩
    · exact hjl (e1.trans e2.symm)

private theorem wm__gh_jkivilin_36545d7c_15 : True := trivial

theorem swapcd (H : NK0 S N s t a b c d K nx sp) : NK0 S N s t a b d c K nx sp := H.symm.swap.symm

theorem two_off (H : NK0 S N s t a b c d K nx sp) (haK : a ∉ K) (hbK : b ∈ K) (hcK : c ∉ K) (hdK : d ∈ K) :
    ∀ m ∈ K, m = b ∨ m = d := by
  classical
  have hP : ∀ x ∈ Zs S s t, x ∉ K → x = a ∨ x = c := by
    intro x hx hxK
    rcases H.special_off hx hxK with e | e | e | e
    · exact Or.inl e
    · exact absurd (e ▸ hbK) hxK
    · exact Or.inr e
    · exact absurd (e ▸ hdK) hxK
  have F : ∀ p pb, p ∈ Zs S s t → p ∉ K → pb ∈ K → (∀ y, Pair a b c d y p → y ≠ p → y = pb) →
      ∀ k ∈ K, k ∈ N p → k ≠ pb → ∃ w ∈ K, nx w = k ∧ sp w = p := by
    intro p pb hp hpK hpbK hpart k hk hkp hkpb
    have hno : ¬ Pair a b c d p k := fun hpr => hkpb (hpart k (pair_symm hpr) (fun e => hpK (e ▸ hk)))
    obtain ⟨w, hw, e1, e2 | ⟨h1, h2, h3, -⟩⟩ := H.point_back hp hpK hk hkp hno
    · exact ⟨w, hw, e1, e2⟩
    · exact absurd (hpart _ h3 h2 ▸ hpbK) h1
  have G : ∀ p pb, pb ∈ K → (∀ y, Pair a b c d y p → y ≠ p → y = pb) →
      ∀ w ∈ K, sp w = p → w ≠ pb → ∃ x ∈ K, nx x = w ∧ sp x = p := by
    intro p pb hpbK hpart w hw hsw hwpb
    have hpK : p ∉ K := hsw ▸ (H.form w hw).2.2.1
    have hno : ¬ Pair a b c d w (sp w) := by
      rw [hsw]
      exact fun hpr => hwpb (hpart w hpr (fun e => hpK (e ▸ hw)))
    obtain ⟨x, hx, e1, e2 | ⟨h1, h2, h3, -⟩⟩ := H.spare_back hw hno
    · exact ⟨x, hx, e1, e2.trans hsw⟩
    · rw [hsw] at h2 h3
      exact absurd (hpart _ h3 h2 ▸ hpbK) h1
  have cov : ∀ k ∈ K, ∃ w, (w = a ∨ w = c) ∧ k ∈ N w ∧ nx k ∈ N w := by
    intro k hk
    have hnK := (H.form k hk).1
    have hno : ¬ Pair a b c d k (nx k) := by
      intro hpr
      have hne : k ≠ nx k := fun e => H.loopZ (H.kZ hk) (by
        have := H.nxN hk
        rwa [← e] at this)
      rcases H.pair_cases hpr hne with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩
      · exact haK (e ▸ hk)
      · exact haK (e ▸ hnK)
      · exact hcK (e ▸ hk)
      · exact hcK (e ▸ hnK)
    obtain ⟨v, hvZ, hvK, hkv, hnv⟩ := H.cov3 hk hno
    exact ⟨v, hP v hvZ hvK, hkv, hnv⟩
  have hac' : a ∉ N c := fun h => by
    have := H.offK H.cZ H.aZ hcK haK h
    exact H.ad (H.pc (pair_symm this) H.ac)
  have hca' : c ∉ N a := fun h => by
    have := H.offK H.aZ H.cZ haK hcK h
    exact H.bc (H.pa (pair_symm this) H.ac.symm).symm
  intro m hm
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨j, hjK, hjm⟩ := H.pred hm
  have hord : OrdArc S N s t a b c d j m := by
    refine ordArc_iff.2 ⟨H.kZ hjK, H.kZ hm, hjm ▸ H.nxN hjK, ?_⟩
    intro hpr
    have hne : j ≠ m := fun e => H.loopZ (H.kZ hjK) (by
      have := H.nxN hjK
      rw [hjm] at this
      exact e ▸ this)
    rcases H.pair_cases hpr hne with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩
    · exact haK (e ▸ hjK)
    · exact haK (e ▸ hm)
    · exact hcK (e ▸ hjK)
    · exact hcK (e ▸ hm)
  rcases hP (sp j) (H.form j hjK).2.1 (H.form j hjK).2.2.1 with e | e
  · exact H.two_off_core H.aZ haK H.cZ hcK H.ac hbK hdK H.bd hP
      (F a b H.aZ haK hbK (fun y hp hy => H.pa hp hy)) (F c d H.cZ hcK hdK (fun y hp hy => H.pc hp hy))
      (G c d hdK (fun y hp hy => H.pc hp hy)) hac' cov hjK hjm hm hcon.1 hcon.2 e hord
  · exact H.two_off_core H.cZ hcK H.aZ haK H.ac.symm hdK hbK H.bd.symm (fun x hx hxK => (hP x hx hxK).symm)
      (F c d H.cZ hcK hdK (fun y hp hy => H.pc hp hy)) (F a b H.aZ haK hbK (fun y hp hy => H.pa hp hy))
      (G a b hbK (fun y hp hy => H.pa hp hy)) hca'
      (fun k hk => by
        obtain ⟨w, hw, h1, h2⟩ := cov k hk
        exact ⟨w, hw.symm, h1, h2⟩) hjK hjm hm hcon.2 hcon.1 e hord

theorem K_special (H : NK0 S N s t a b c d K nx sp) : ∀ k ∈ K, k = a ∨ k = b ∨ k = c ∨ k = d := by
  classical
  intro k hk
  by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K <;> by_cases hcK : c ∈ K <;> by_cases hdK : d ∈ K
  ·
    rcases H.sp_special hk with e | e | e | e
    · exact absurd (e ▸ haK) (H.form k hk).2.2.1
    · exact absurd (e ▸ hbK) (H.form k hk).2.2.1
    · exact absurd (e ▸ hcK) (H.form k hk).2.2.1
    · exact absurd (e ▸ hdK) (H.form k hk).2.2.1
  · have := H.symm.swap.one_off hdK hcK haK hbK k hk; tauto
  · have := H.symm.one_off hcK hdK haK hbK k hk; tauto
  · have := H.symm.pp hcK hdK k hk; tauto
  · have := H.swap.one_off hbK haK hcK hdK k hk; tauto
  · have := H.swapcd.swap.two_off hbK haK hdK hcK k hk; tauto
  · have := H.swap.two_off hbK haK hcK hdK k hk; tauto
  · have := H.symm.pp hcK hdK k hk; tauto
  · have := H.one_off haK hbK hcK hdK k hk; tauto
  · have := H.swapcd.two_off haK hbK hdK hcK k hk; tauto
  · have := H.two_off haK hbK hcK hdK k hk; tauto
  · have := H.symm.pp hcK hdK k hk; tauto
  · have := H.pp haK hbK k hk; tauto
  · have := H.pp haK hbK k hk; tauto
  · have := H.pp haK hbK k hk; tauto
  · have := H.pp haK hbK k hk; tauto

omit [DecidableEq V] in

theorem four_prop {ab ac ad ba bc bd ca cb cd da db dc : Prop}
    (a1 : ab ∨ ac) (a2 : ab ∨ ad) (a3 : ac ∨ ad) (b1 : ba ∨ bc) (b2 : ba ∨ bd) (b3 : bc ∨ bd)
    (c1 : ca ∨ cb) (c2 : ca ∨ cd) (c3 : cb ∨ cd) (d1 : da ∨ db) (d2 : da ∨ dc) (d3 : db ∨ dc)
    (R1 : ¬ (ac ∧ db)) (R2 : ¬ (ad ∧ cb)) (R3 : ¬ (bc ∧ da)) (R4 : ¬ (bd ∧ ca))
    (R5 : ¬ (ab ∧ ba ∧ cd ∧ dc)) : False := by
  by_cases hac : ac
  · by_cases had : ad
    · have ndb : ¬ db := fun h => R1 ⟨hac, h⟩
      have ncb : ¬ cb := fun h => R2 ⟨had, h⟩
      have hda := d1.resolve_right ndb
      have hca := c1.resolve_right ncb
      have nbc : ¬ bc := fun h => R3 ⟨h, hda⟩
      have nbd : ¬ bd := fun h => R4 ⟨h, hca⟩
      exact b3.elim nbc nbd
    · have hab := a2.resolve_right had
      have ndb : ¬ db := fun h => R1 ⟨hac, h⟩
      have hda := d1.resolve_right ndb
      have hdc := d3.resolve_left ndb
      have nbc : ¬ bc := fun h => R3 ⟨h, hda⟩
      have hba := b1.resolve_right nbc
      have hbd := b3.resolve_left nbc
      have nca : ¬ ca := fun h => R4 ⟨hbd, h⟩
      have hcd := c2.resolve_left nca
      exact R5 ⟨hab, hba, hcd, hdc⟩
  · have hab := a1.resolve_right hac
    have had := a3.resolve_left hac
    have ncb : ¬ cb := fun h => R2 ⟨had, h⟩
    have hca := c1.resolve_right ncb
    have hcd := c3.resolve_left ncb
    have nbd : ¬ bd := fun h => R4 ⟨h, hca⟩
    have hba := b2.resolve_right nbd
    have hbc := b3.resolve_right nbd
    have nda : ¬ da := fun h => R3 ⟨hbc, h⟩
    have hdc := d2.resolve_left nda
    exact R5 ⟨hab, hba, hcd, hdc⟩

theorem miss_one {T X : Finset V} (hsub : X ⊆ T) (hT : T.card ≤ 4) (hc : X.card = 3) {e1 e2 : V}
    (h1 : e1 ∈ T) (h2 : e2 ∈ T) (hne : e1 ≠ e2) : e1 ∈ X ∨ e2 ∈ X := by
  by_contra hcon
  rw [not_or] at hcon
  have hsub2 : X ⊆ (T.erase e1).erase e2 := by
    intro w hw
    refine Finset.mem_erase.2 ⟨fun e => hcon.2 (e ▸ hw), Finset.mem_erase.2 ⟨fun e => hcon.1 (e ▸ hw), hsub hw⟩⟩
  have := Finset.card_le_card hsub2
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, h2⟩), Finset.card_erase_of_mem h1] at this
  omega

theorem split4 (H : NK0 S N s t a b c d K nx sp) {x y z w : V} (hx : x ∈ N s) (hz : z ∈ N t)
    (hxy : y ∈ N x) (hyx : x ∈ N y ∨ s ∈ N y) (hzw : w ∈ N z) (hwz : z ∈ N w ∨ t ∈ N w)
    (hxZ : x ∈ Zs S s t) (hyZ : y ∈ Zs S s t) (hzZ : z ∈ Zs S s t) (hwZ : w ∈ Zs S s t)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) : False := by
  have hZ := @Min.Zmem V _ S N s t a b c d H.h
  apply H.h.no
  refine ⟨{s, x, y}, {t, z, w}, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rintro v (rfl | rfl | rfl)
    · exact H.h.sS
    · exact (hZ.1 hxZ).2.2
    · exact (hZ.1 hyZ).2.2
  · rintro v (rfl | rfl | rfl)
    · exact H.h.tS
    · exact (hZ.1 hzZ).2.2
    · exact (hZ.1 hwZ).2.2
  · rw [Set.disjoint_left]
    rintro v (rfl | rfl | rfl) (e | e | e)
    · exact H.h.st e
    · exact (hZ.1 hzZ).2.1 e.symm
    · exact (hZ.1 hwZ).2.1 e.symm
    · exact (hZ.1 hxZ).1 e
    · exact hxz e
    · exact hxw e
    · exact (hZ.1 hyZ).1 e
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_16
    · exact hyz e
    · exact hyw e
  · rintro v (rfl | rfl | rfl)
    · exact ⟨x, hx, by simp⟩
    · exact ⟨y, hxy, by simp⟩
    · rcases hyx with h | h
      · exact ⟨x, h, by simp⟩
      · exact ⟨s, h, by simp⟩
  · rintro v (rfl | rfl | rfl)
    · exact ⟨z, hz, by simp⟩
    · exact ⟨w, hzw, by simp⟩
    · rcases hwz with h | h
      · exact ⟨z, h, by simp⟩
      · exact ⟨t, h, by simp⟩

private theorem wm__gh_jkivilin_36545d7c_16 : True := trivial

theorem four_split (H : NK0 S N s t a b c d K nx sp) (hall : ∀ z ∈ Zs S s t, z = a ∨ z = b ∨ z = c ∨ z = d) :
    False := by
  classical
  have hZ := @Min.Zmem V _ S N s t a b c d H.h
  have haN : a ∈ N s := by rw [H.h.Ns]; simp
  have hbN : b ∈ N s := by rw [H.h.Ns]; simp
  have hcN : c ∈ N t := by rw [H.h.Nt]; simp
  have hdN : d ∈ N t := by rw [H.h.Nt]; simp
  have ab := H.ab; have ac := H.ac; have ad := H.ad; have bc := H.bc; have bd := H.bd; have cd := H.cd

  have outs : ∀ x hm o1 o2 o3, x ∈ Zs S s t → (∀ w ∈ N x, w ∈ Zs S s t → w = o1 ∨ w = o2 ∨ w = o3) →
      (∀ w ∈ N x, w ∉ Zs S s t → w = hm) → N x ⊆ {hm, o1, o2, o3} := by
    intro x hm o1 o2 o3 _ h1 h2 w hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hwZ : w ∈ Zs S s t
    · exact Or.inr (h1 w hw hwZ)
    · exact Or.inl (h2 w hw hwZ)
  have c4 : ∀ hm o1 o2 o3 : V, ({hm, o1, o2, o3} : Finset V).card ≤ 4 := fun hm o1 o2 o3 =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have offZ : ∀ x ∈ Zs S s t, ∀ w ∈ N x, w ∉ Zs S s t → w = s ∨ w = t := by
    intro x hx w hw hwZ
    by_contra hcon
    rw [not_or] at hcon
    exact hwZ (hZ.2 ⟨hcon.2, hcon.1, H.h.gr.sub x (hZ.1 hx).2.2 hw⟩)
  have sa : s ∉ N a := H.h.rule2 haN (hZ.1 H.aZ).1
  have sb : s ∉ N b := H.h.rule2 hbN (hZ.1 H.bZ).1
  have tc : t ∉ N c := H.h.symm.rule2 hcN (hZ.1 H.cZ).2.1
  have td : t ∉ N d := H.h.symm.rule2 hdN (hZ.1 H.dZ).2.1
  have Na : N a ⊆ {t, b, c, d} := outs a t b c d H.aZ
    (fun w hw hwZ => by
      rcases hall w hwZ with e | e | e | e
      · exact absurd (e ▸ hw) (H.loopZ H.aZ)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e))
    (fun w hw hwZ => (offZ a H.aZ w hw hwZ).resolve_left (fun e => sa (e ▸ hw)))
  have Nb : N b ⊆ {t, a, c, d} := outs b t a c d H.bZ
    (fun w hw hwZ => by
      rcases hall w hwZ with e | e | e | e
      · exact Or.inl e
      · exact absurd (e ▸ hw) (H.loopZ H.bZ)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e))
    (fun w hw hwZ => (offZ b H.bZ w hw hwZ).resolve_left (fun e => sb (e ▸ hw)))
  have Nc : N c ⊆ {s, a, b, d} := outs c s a b d H.cZ
    (fun w hw hwZ => by
      rcases hall w hwZ with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact absurd (e ▸ hw) (H.loopZ H.cZ)
      · exact Or.inr (Or.inr e))
    (fun w hw hwZ => (offZ c H.cZ w hw hwZ).resolve_right (fun e => tc (e ▸ hw)))
  have Nd : N d ⊆ {s, a, b, c} := outs d s a b c H.dZ
    (fun w hw hwZ => by
      rcases hall w hwZ with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd (e ▸ hw) (H.loopZ H.dZ))
    (fun w hw hwZ => (offZ d H.dZ w hw hwZ).resolve_right (fun e => td (e ▸ hw)))
  have da := H.h.deg3 a (hZ.1 H.aZ).2.2
  have db := H.h.deg3 b (hZ.1 H.bZ).2.2
  have dc := H.h.deg3 c (hZ.1 H.cZ).2.2
  have dd := H.h.deg3 d (hZ.1 H.dZ).2.2
  have ta : t ≠ a := (hZ.1 H.aZ).1.symm
  have tb : t ≠ b := (hZ.1 H.bZ).1.symm
  have tcn : t ≠ c := (hZ.1 H.cZ).1.symm
  have tdn : t ≠ d := (hZ.1 H.dZ).1.symm
  have sna : s ≠ a := (hZ.1 H.aZ).2.1.symm
  have snb : s ≠ b := (hZ.1 H.bZ).2.1.symm
  have snc : s ≠ c := (hZ.1 H.cZ).2.1.symm
  have snd : s ≠ d := (hZ.1 H.dZ).2.1.symm
  have ma := fun (e1 e2 : V) (h1 : e1 ∈ ({t, b, c, d} : Finset V)) (h2 : e2 ∈ ({t, b, c, d} : Finset V))
    (hne : e1 ≠ e2) => miss_one Na (c4 _ _ _ _) da h1 h2 hne
  have mb := fun (e1 e2 : V) (h1 : e1 ∈ ({t, a, c, d} : Finset V)) (h2 : e2 ∈ ({t, a, c, d} : Finset V))
    (hne : e1 ≠ e2) => miss_one Nb (c4 _ _ _ _) db h1 h2 hne
  have mc := fun (e1 e2 : V) (h1 : e1 ∈ ({s, a, b, d} : Finset V)) (h2 : e2 ∈ ({s, a, b, d} : Finset V))
    (hne : e1 ≠ e2) => miss_one Nc (c4 _ _ _ _) dc h1 h2 hne
  have md := fun (e1 e2 : V) (h1 : e1 ∈ ({s, a, b, c} : Finset V)) (h2 : e2 ∈ ({s, a, b, c} : Finset V))
    (hne : e1 ≠ e2) => miss_one Nd (c4 _ _ _ _) dd h1 h2 hne

  have R1 : ¬ (c ∈ N a ∧ b ∈ N d) := fun h =>
    H.split4 haN hdN h.1 (mc a s (by simp) (by simp) sna.symm) h.2 (mb d t (by simp) (by simp) tdn.symm)
      H.aZ H.cZ H.dZ H.bZ ad ab cd bc.symm
  have R2 : ¬ (d ∈ N a ∧ b ∈ N c) := fun h =>
    H.split4 haN hcN h.1 (md a s (by simp) (by simp) sna.symm) h.2 (mb c t (by simp) (by simp) tcn.symm)
      H.aZ H.dZ H.cZ H.bZ ac ab cd.symm bd.symm
  have R3 : ¬ (c ∈ N b ∧ a ∈ N d) := fun h =>
    H.split4 hbN hdN h.1 (mc b s (by simp) (by simp) snb.symm) h.2 (ma d t (by simp) (by simp) tdn.symm)
      H.bZ H.cZ H.dZ H.aZ bd ab.symm cd ac.symm
  have R4 : ¬ (d ∈ N b ∧ a ∈ N c) := fun h =>
    H.split4 hbN hcN h.1 (md b s (by simp) (by simp) snb.symm) h.2 (ma c t (by simp) (by simp) tcn.symm)
      H.bZ H.dZ H.cZ H.aZ bc ab.symm cd.symm ad.symm
  have R5 : ¬ (b ∈ N a ∧ a ∈ N b ∧ d ∈ N c ∧ c ∈ N d) := fun h =>
    H.split4 haN hcN h.1 (Or.inl h.2.1) h.2.2.1 (Or.inl h.2.2.2) H.aZ H.bZ H.cZ H.dZ ac ad bc bd

  have a1 := ma b c (by simp) (by simp) bc
  have a2 := ma b d (by simp) (by simp) bd
  have a3 := ma c d (by simp) (by simp) cd
  have b1 := mb a c (by simp) (by simp) ac
  have b2 := mb a d (by simp) (by simp) ad
  have b3 := mb c d (by simp) (by simp) cd
  have c1 := mc a b (by simp) (by simp) ab
  have c2 := mc a d (by simp) (by simp) ad
  have c3 := mc b d (by simp) (by simp) bd
  have d1 := md a b (by simp) (by simp) ab
  have d2 := md a c (by simp) (by simp) ac
  have d3 := md b c (by simp) (by simp) bc
  exact four_prop a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 R1 R2 R3 R4 R5

end NK0

structure NK1 (S : Finset V) (N : V → Finset V) (s t a b d : V) (K : Finset V) (nx sp : V → V) : Prop
    extends NK S N s t a b a d K nx sp where
  ab : a ≠ b
  ad : a ≠ d
  bd : b ≠ d
  aZ : a ∈ Zs S s t
  bZ : b ∈ Zs S s t
  dZ : d ∈ Zs S s t

namespace NK1

variable {S : Finset V} {N : V → Finset V} {s t a b d : V} {K : Finset V} {nx sp : V → V}

theorem symm (H : NK1 S N s t a b d K nx sp) : NK1 S N t s a d b K nx sp := by
  refine ⟨H.toNK.symm, H.ad, H.ab, H.bd.symm, ?_, ?_, ?_⟩ <;> rw [Zs_comm]
  · exact H.aZ
  · exact H.dZ
  · exact H.bZ

theorem pair_symm {x y : V} (hp : Pair a b a d x y) : Pair a b a d y x := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨h2, h1⟩

theorem pb (H : NK1 S N s t a b d K nx sp) {v : V} (hp : Pair a b a d v b) (hv : v ≠ b) : v = a := by
  have := H.bd; have := H.ab
  rcases hp with ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, h | h⟩ <;> simp_all

theorem pd (H : NK1 S N s t a b d K nx sp) {v : V} (hp : Pair a b a d v d) (hv : v ≠ d) : v = a := by
  have := H.bd; have := H.ad
  rcases hp with ⟨rfl | rfl, h | h⟩ | ⟨rfl | rfl, -⟩ <;> simp_all

theorem pa (H : NK1 S N s t a b d K nx sp) {v : V} (hp : Pair a b a d v a) (hv : v ≠ a) : v = b ∨ v = d := by
  rcases hp with ⟨h | h, -⟩ | ⟨h | h, -⟩
  · exact absurd h hv
  · exact Or.inl h
  · exact absurd h hv
  · exact Or.inr h

theorem haN (H : NK1 S N s t a b d K nx sp) : a ∈ N s := by rw [H.h.Ns]; simp
theorem hbN (H : NK1 S N s t a b d K nx sp) : b ∈ N s := by rw [H.h.Ns]; simp
theorem haN' (H : NK1 S N s t a b d K nx sp) : a ∈ N t := by rw [H.h.Nt]; simp
theorem hdN (H : NK1 S N s t a b d K nx sp) : d ∈ N t := by rw [H.h.Nt]; simp

theorem sa (H : NK1 S N s t a b d K nx sp) : s ∉ N a := H.h.rule2 H.haN (H.h.Zmem.1 H.aZ).1
theorem sb (H : NK1 S N s t a b d K nx sp) : s ∉ N b := H.h.rule2 H.hbN (H.h.Zmem.1 H.bZ).1
theorem ta (H : NK1 S N s t a b d K nx sp) : t ∉ N a := H.h.symm.rule2 H.haN' (H.h.Zmem.1 H.aZ).2.1
theorem td (H : NK1 S N s t a b d K nx sp) : t ∉ N d := H.h.symm.rule2 H.hdN (H.h.Zmem.1 H.dZ).2.1

theorem aK (H : NK1 S N s t a b d K nx sp) : a ∉ K := by
  intro h
  rcases (Finset.mem_filter.1 (H.hK.sub h)).2 with e | e
  · exact H.sa e
  · exact H.ta e

theorem aOut (H : NK1 S N s t a b d K nx sp) {w : V} (hw : w ∈ N a) : w ∈ Zs S s t :=
  H.h.Zmem.2 ⟨fun e => H.ta (e ▸ hw), fun e => H.sa (e ▸ hw), H.h.gr.sub a (H.h.Zmem.1 H.aZ).2.2 hw⟩

theorem n3ab (H : NK1 S N s t a b d K nx sp) (hbK : b ∉ K) (h1 : b ∈ N a) (h2 : a ∈ N b) : False := by
  have hZ := @Min.Zmem V _ S N s t a b a d H.h

  have hd : ∃ w ∈ N d, w ∈ K ∨ (w = d ∧ False) ∨ (d ∈ K ∧ w = nx d) := by
    by_cases hdK : d ∈ K
    · exact ⟨nx d, H.nxN hdK, Or.inr (Or.inr ⟨hdK, rfl⟩)⟩
    · obtain ⟨y, hy, y', hy', hne, hyZ, hy'Z⟩ := H.two H.dZ
      by_contra hcon
      push Not at hcon
      have e1 : y = a := H.pd (pair_symm (H.offK H.dZ hyZ hdK (fun h => (hcon y hy).1 h) hy))
        (fun e => H.loopZ H.dZ (e ▸ hy))
      have e2 : y' = a := H.pd (pair_symm (H.offK H.dZ hy'Z hdK (fun h => (hcon y' hy').1 h) hy'))
        (fun e => H.loopZ H.dZ (e ▸ hy'))
      exact hne (e1.trans e2.symm)
  apply H.h.no
  refine ⟨{s, a, b}, insert t (insert d (K : Set V)), by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rintro v (rfl | rfl | rfl)
    · exact H.h.sS
    · exact (hZ.1 H.aZ).2.2
    · exact (hZ.1 H.bZ).2.2
  · rintro v (rfl | rfl | hv)
    · exact H.h.tS
    · exact (hZ.1 H.dZ).2.2
    · exact (hZ.1 (H.kZ hv)).2.2
  · rw [Set.disjoint_left]
    rintro v (rfl | rfl | rfl) (e | e | e)
    · exact H.h.st e
    · exact (hZ.1 H.dZ).2.1 e.symm
    · exact (hZ.1 (H.kZ e)).2.1 rfl
    · exact (hZ.1 H.aZ).1 e
    · exact H.ad e
    · exact H.aK e
    · exact (hZ.1 H.bZ).1 e
    · exact H.bd e
    · exact hbK e
  · rintro v (rfl | rfl | rfl)
    · exact ⟨a, H.haN, by simp⟩
    · exact ⟨b, h1, by simp⟩
    · exact ⟨a, h2, by simp⟩
  · rintro v (rfl | rfl | hv)
    · exact ⟨d, H.hdN, by simp⟩
    · obtain ⟨w, hw, hwK | ⟨-, hf⟩ | ⟨hdK, e⟩⟩ := hd
      · exact ⟨w, hw, Or.inr (Or.inr hwK)⟩
      · exact absurd hf id
      · exact ⟨w, hw, Or.inr (Or.inr (e ▸ (H.form v hdK).1))⟩
    · exact ⟨nx v, H.nxN hv, Or.inr (Or.inr (H.form v hv).1)⟩

theorem n3ad (H : NK1 S N s t a b d K nx sp) (hdK : d ∉ K) (h1 : d ∈ N a) (h2 : a ∈ N d) : False :=
  H.symm.n3ab hdK h1 h2

theorem special_off (H : NK1 S N s t a b d K nx sp) {u : V} (hu : u ∈ Zs S s t) (huK : u ∉ K) :
    u = a ∨ u = b ∨ u = d := by
  classical
  by_contra hsp
  simp only [not_or] at hsp
  have hns : ∀ y, ¬ Pair a b a d u y ∧ ¬ Pair a b a d y u := by
    intro y
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> tauto
  have hall := H.nonspecial_all hu huK hns

  have cls : ∀ z, z ∈ N a → z = b ∨ z = d := by
    intro z hz
    have hzZ := H.aOut hz
    have hza : z ≠ a := fun e => H.loopZ H.aZ (e ▸ hz)
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_17
    by_cases hzK : z ∈ K
    swap
    · exact H.pa (pair_symm (H.offK H.aZ hzZ H.aK hzK hz)) hza
    by_contra hno
    have hnp : ¬ Pair a b a d a z := fun hp => hno (H.pa (pair_symm hp) hza)
    rcases H.cov2 H.aZ H.aK hzK hz hnp with ⟨w, hw, -, e'⟩ | ⟨v, hvZ, hvK, hva, hp, hav, hzv⟩
    · exact (hns a).2 ((hall w hw).symm.trans e' ▸ Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)
    ·
      have hvz : ¬ Pair a b a d v z := by
        intro hp'
        rcases H.pa hp hva with rfl | rfl
        · exact hza (H.pb (pair_symm hp') (fun e => hvK (e ▸ hzK)))
        · exact hza (H.pd (pair_symm hp') (fun e => hvK (e ▸ hzK)))
      rcases H.cov2 hvZ hvK hzK hzv hvz with ⟨w, hw, -, e'⟩ | ⟨v', -, -, hv'v, hp', hvv', -⟩
      · have : v = u := e'.symm.trans (hall w hw)
        exact (hns a).1 (this ▸ hp)
      · rcases H.pa hp hva with rfl | rfl
        · have : v' = a := H.pb hp' hv'v
          exact H.n3ab hvK (this ▸ hvv') hav
        · have : v' = a := H.pd hp' hv'v
          exact H.n3ad hvK (this ▸ hvv') hav

  have hsub : N a ⊆ {b, d} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact cls z hz
  have := Finset.card_le_card hsub
  have h2 : ({b, d} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have := H.h.deg3 a (H.h.Zmem.1 H.aZ).2.2
  omega

private theorem wm__gh_jkivilin_36545d7c_17 : True := trivial

theorem sp_special (H : NK1 S N s t a b d K nx sp) {k : V} (hk : k ∈ K) : sp k = a ∨ sp k = b ∨ sp k = d :=
  H.special_off (H.form k hk).2.1 (H.form k hk).2.2.1

theorem noPairK (H : NK1 S N s t a b d K nx sp) {k : V} (hk : k ∈ K) : ¬ Pair a b a d k (nx k) := by
  have hnK := (H.form k hk).1
  rintro (⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩)
  all_goals first
    | exact H.aK (h1 ▸ hk)
    | exact H.aK (h2 ▸ hnK)
    | exact H.loopZ (H.kZ hk) (by
        have := H.nxN hk
        rw [h2, ← h1] at this
        exact this)

theorem cov (H : NK1 S N s t a b d K nx sp) {k : V} (hk : k ∈ K) :
    ∃ v, v ∉ K ∧ (v = a ∨ v = b ∨ v = d) ∧ k ∈ N v ∧ nx k ∈ N v := by
  obtain ⟨v, hvZ, hvK, hkv, hnv⟩ := H.cov3 hk (H.noPairK hk)
  exact ⟨v, hvK, H.special_off hvZ hvK, hkv, hnv⟩

theorem xb (H : NK1 S N s t a b d K nx sp) : ∃ w ∈ Zs S s t, w ≠ b ∧ s ∈ N w ∧ b ∈ N w := by
  have hZ := @Min.Zmem V _ S N s t a b a d H.h
  obtain ⟨w, hwS, hws, hwb, hsw, hbw⟩ := H.h.cover H.h.sS H.hbN (fun e => (hZ.1 H.bZ).1 e.2) (fun e => H.h.st e.1)
  have hwt : w ≠ t := by
    rintro rfl
    rw [H.h.Nt] at hbw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbw
    rcases hbw with e | e | e
    · exact (hZ.1 H.bZ).2.1 e
    · exact H.ab e.symm
    · exact H.bd e
  exact ⟨w, hZ.2 ⟨hwt, hws, hwS⟩, hwb, hsw, hbw⟩

theorem back_b (H : NK1 S N s t a b d K nx sp) (hbK : b ∉ K) (h1 : ∃ w ∈ K, sp w = b) (h2 : ∃ w ∈ K, sp w ≠ b) :
    ∃ j ∈ K, sp j = b ∧ b ∈ N a ∧ j ∈ N a := by
  classical
  by_contra hcon
  push Not at hcon
  let W : Finset V := K.filter (fun w => sp w = b)
  have hW : ∀ w, w ∈ W ↔ w ∈ K ∧ sp w = b := fun w => by simp [W]
  obtain ⟨w0, hw0, e0⟩ := h1
  have hWK : W = K := by
    refine H.all_of_pred W (Finset.filter_subset _ _) ⟨w0, (hW w0).2 ⟨hw0, e0⟩⟩ ?_
    intro w hw
    obtain ⟨hwK, e⟩ := (hW w).1 hw
    have hno : ¬ Pair a b a d w (sp w) := by
      rw [e]
      exact fun hp => H.aK (H.pb hp (fun e' => hbK (e' ▸ hwK)) ▸ hwK)
    rcases H.cov1 hwK hno with ⟨v, hv, e1, e2⟩ | ⟨v, -, -, hvb, hp, hbv, hwv⟩
    · exact ⟨v, (hW v).2 ⟨hv, e2.trans e⟩, e1⟩
    · rw [e] at hvb hp hbv
      have hva : v = a := H.pb hp hvb
      exact absurd (hva ▸ hwv) (hcon w hwK e (hva ▸ hbv))
  obtain ⟨w1, hw1, e1⟩ := h2
  exact e1 ((hW w1).1 (hWK ▸ hw1)).2

theorem s3 (H : NK1 S N s t a b d K nx sp) (hbK : b ∉ K) (hdK : d ∉ K) : False := by

  have spb : ∀ {s t a b d : V} (H : NK1 S N s t a b d K nx sp), b ∉ K → d ∉ K → ∃ w ∈ K, sp w = b := by
    intro s t a b d H hbK hdK
    obtain ⟨w, hwZ, hwb, hsw, hbw⟩ := H.xb
    have hwK : w ∈ K := by
      by_contra hwK
      rcases H.special_off hwZ hwK with rfl | rfl | rfl
      · exact H.sa hsw
      · exact hwb rfl
      · have := H.offK H.dZ H.bZ hdK hbK hbw
        exact H.ad (H.pb this H.bd.symm).symm
    refine ⟨w, hwK, ?_⟩
    rcases H.outZ hwK hbw H.bZ with e | e
    · exact absurd (e ▸ (H.form w hwK).1) hbK
    · exact e.symm
  obtain ⟨w1, hw1, e1⟩ := spb H hbK hdK
  obtain ⟨w2, hw2, e2⟩ := spb H.symm hdK hbK
  obtain ⟨j1, hj1, f1, hab, hj1a⟩ := H.back_b hbK ⟨w1, hw1, e1⟩ ⟨w2, hw2, fun e => H.bd (e.symm.trans e2)⟩
  obtain ⟨j2, hj2, f2, had, hj2a⟩ := H.symm.back_b hdK ⟨w2, hw2, e2⟩ ⟨w1, hw1, fun e => H.bd (e1.symm.trans e)⟩
  exact H.h.four (H.h.Zmem.1 H.aZ).2.2 hab had hj1a hj2a H.bd (fun e => H.bd ((f1.symm.trans (e ▸ f2))))
    (fun e => hbK (e ▸ hj1)) (fun e => hbK (e ▸ hj2)) (fun e => hdK (e ▸ hj1)) (fun e => hdK (e ▸ hj2))

theorem s1 (H : NK1 S N s t a b d K nx sp) (hbK : b ∈ K) (hdK : d ∈ K) :
    ∃ v ∈ Zs S s t, v ≠ a ∧ v ≠ b ∧ v ≠ d ∧ ∀ z ∈ Zs S s t, z = a ∨ z = b ∨ z = d ∨ z = v := by
  classical
  have offa : ∀ v, v ∈ Zs S s t → v ∉ K → v = a := by
    intro v hvZ hvK
    rcases H.special_off hvZ hvK with e | e | e
    · exact e
    · exact absurd (e ▸ hbK) hvK
    · exact absurd (e ▸ hdK) hvK
  have KN : ∀ k ∈ K, k ∈ N a := by
    intro k hk
    obtain ⟨v, hvK, -, hkv, -⟩ := H.cov hk
    obtain ⟨v', hv'Z, hv'K, hkv', -⟩ := H.cov3 hk (H.noPairK hk)
    exact offa v' hv'Z hv'K ▸ hkv'
  have NK' : ∀ w ∈ N a, w ∈ K := by
    intro w hw
    by_contra hwK
    exact H.loopZ H.aZ (offa w (H.aOut hw) hwK ▸ hw)
  have hda := H.h.deg3 a (H.h.Zmem.1 H.aZ).2.2
  obtain ⟨v, hv, hvb, hvd⟩ : ∃ v ∈ N a, v ≠ b ∧ v ≠ d := by
    by_contra hcon
    push Not at hcon
    have hsub : N a ⊆ {b, d} := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hwb : w = b
      · exact Or.inl hwb
      · exact Or.inr (hcon w hw hwb)
    have := Finset.card_le_card hsub
    have h2 : ({b, d} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hvK := NK' v hv
  refine ⟨v, H.kZ hvK, fun e => H.aK (e ▸ hvK), hvb, hvd, ?_⟩
  intro z hz
  by_cases hzK : z ∈ K
  · by_contra hcon
    simp only [not_or] at hcon
    exact H.h.four (H.h.Zmem.1 H.aZ).2.2 (KN b hbK) (KN d hdK) hv (KN z hzK) H.bd (Ne.symm hcon.2.2.2)
      (Ne.symm hvb) (Ne.symm hcon.2.1) (Ne.symm hvd) (Ne.symm hcon.2.2.1)
  · exact Or.inl (offa z hz hzK)

theorem s2_ds (H : NK1 S N s t a b d K nx sp) (hbK : b ∈ K) (hdK : d ∉ K) : s ∈ N d := by
  classical
  have hZ := @Min.Zmem V _ S N s t a b a d H.h
  have off : ∀ v, v ∈ Zs S s t → v ∉ K → s ∈ N v → v = d := by
    intro v hvZ hvK hsv
    rcases H.special_off hvZ hvK with e | e | e
    · exact absurd (e ▸ hsv) H.sa
    · exact absurd (e ▸ hbK) hvK
    · exact e
  obtain ⟨w, hwZ, hwb, hsw, hbw⟩ := H.xb
  by_cases hwK : w ∈ K
  swap
  · exact off w hwZ hwK hsw ▸ hsw
  let W : Finset V := K.filter (fun k => s ∈ N k)
  have hW : ∀ k, k ∈ W ↔ k ∈ K ∧ s ∈ N k := fun k => by simp [W]
  by_contra hsd
  have hWK : W = K := by
    refine H.all_of_pred W (Finset.filter_subset _ _) ⟨w, (hW w).2 ⟨hwK, hsw⟩⟩ ?_
    intro k hk
    obtain ⟨hkK, hsk⟩ := (hW k).1 hk
    have hkZ := hZ.1 (H.kZ hkK)
    obtain ⟨v, hvS, hvk, hvs, hkv, hsv⟩ := H.h.cover hkZ.2.2 hsk (fun e => hkZ.2.1 e.1) (fun e => hkZ.1 e.1)
    have hvt : v ≠ t := by
      rintro rfl
      rw [H.h.Nt] at hkv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkv
      rcases hkv with e | e | e
      · exact hkZ.2.1 e
      · exact H.aK (e ▸ hkK)
      · exact hdK (e ▸ hkK)
    have hvZ : v ∈ Zs S s t := hZ.2 ⟨hvt, hvs, hvS⟩
    by_cases hvK : v ∈ K
    · exact ⟨v, (hW v).2 ⟨hvK, hsv⟩, (H.inK hvK hkv hkK).symm⟩
    · exact absurd (off v hvZ hvK hsv ▸ hsv) hsd
  exact H.sb ((hW b).1 (hWK ▸ hbK)).2

theorem two_in_pair (H : NK S N s t a b a d K nx sp) {p q k k' : V} (hk : k ∈ K) (hk' : k' ∈ K) (hne : k ≠ k')
    (h1 : k = p ∨ k = q) (h2 : nx k = p ∨ nx k = q) (h3 : k' = p ∨ k' = q) (h4 : nx k' = p ∨ nx k' = q) :
    ∀ x ∈ K, x = k ∨ x = k' := by
  classical
  have nl : ∀ {x}, x ∈ K → nx x ≠ x := fun {x} hx e => H.loopZ (H.kZ hx) (by
    have := H.nxN hx
    rwa [e] at this)
  have e1 : nx k = k' := by
    rcases h1 with a1 | a1 <;> rcases h2 with a2 | a2 <;> rcases h3 with a3 | a3
    all_goals first
      | exact absurd (a2.trans a1.symm) (nl hk)
      | exact absurd (a1.trans a3.symm) hne
      | exact a2.trans a3.symm
  have e2 : nx k' = k := by
    rcases h1 with a1 | a1 <;> rcases h3 with a3 | a3 <;> rcases h4 with a4 | a4
    all_goals first
      | exact absurd (a4.trans a3.symm) (nl hk')
      | exact absurd (a1.trans a3.symm) hne
      | exact a4.trans a1.symm
  have hK2 : ({k, k'} : Finset V) = K := by
    apply H.hK.min
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    · exact ⟨k, by simp⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨nx v, H.nxN hk, by simp [e1]⟩
      · exact ⟨nx v, H.nxN hk', by simp [e2]⟩
  intro x hx
  have : x ∈ ({k, k'} : Finset V) := by rw [hK2]; exact hx
  simpa using this

theorem s2 (H : NK1 S N s t a b d K nx sp) (hbK : b ∈ K) (hdK : d ∉ K) :
    ∃ v ∈ Zs S s t, v ≠ a ∧ v ≠ b ∧ v ≠ d ∧ ∀ z ∈ Zs S s t, z = a ∨ z = b ∨ z = d ∨ z = v := by
  classical
  have hZ := @Min.Zmem V _ S N s t a b a d H.h
  have hsZ : s ∉ Zs S s t := fun e => (hZ.1 e).2.1 rfl
  have off : ∀ v, v ∈ Zs S s t → v ∉ K → v = a ∨ v = d := by
    intro v hvZ hvK
    rcases H.special_off hvZ hvK with e | e | e
    · exact Or.inl e
    · exact absurd (e ▸ hbK) hvK
    · exact Or.inr e
  have hsd := H.s2_ds hbK hdK
  obtain ⟨y1, y2, hy12, hy1Z, hy2Z, hNd⟩ := lean_form H.h H.hN H.dZ hsd hsZ
  have hy1 : y1 ∈ N d := by rw [hNd]; simp
  have hy2 : y2 ∈ N d := by rw [hNd]; simp
  have dOut : ∀ w ∈ N d, w ∈ Zs S s t → w = y1 ∨ w = y2 := by
    intro w hw hwZ
    rw [hNd] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw.resolve_left (fun e => hsZ (e ▸ hwZ))
  have npd : ∀ k ∈ K, ¬ Pair a b a d k d := fun k hk hp => H.aK (H.pd hp (fun e => hdK (e ▸ hk)) ▸ hk)
  by_cases had : d ∈ N a
  swap
  · exfalso

    have NaK : ∀ w ∈ N a, w ∈ K := by
      intro w hw
      by_contra hwK
      rcases off w (H.aOut hw) hwK with e | e
      · exact H.loopZ H.aZ (e ▸ hw)
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_18
      · exact had (e ▸ hw)
    have backd : ∀ w ∈ K, sp w = d → ∃ v ∈ K, nx v = w ∧ sp v = d := by
      intro w hw e
      rcases H.cov1 hw (by rw [e]; exact npd w hw) with ⟨v, hv, e1, e2⟩ | ⟨v, -, -, hvd, hp, hdv, -⟩
      · exact ⟨v, hv, e1, e2.trans e⟩
      · rw [e] at hvd hp hdv
        exact absurd (H.pd hp hvd ▸ hdv) had
    by_cases hex : ∃ w ∈ K, sp w = d
    ·
      have hall : ∀ k ∈ K, sp k = d := by
        let W : Finset V := K.filter (fun w => sp w = d)
        have hW : ∀ w, w ∈ W ↔ w ∈ K ∧ sp w = d := fun w => by simp [W]
        obtain ⟨w0, hw0, e0⟩ := hex
        have hWK : W = K := by
          refine H.all_of_pred W (Finset.filter_subset _ _) ⟨w0, (hW w0).2 ⟨hw0, e0⟩⟩ ?_
          intro w hw
          obtain ⟨v, hv, e1, e2⟩ := backd w ((hW w).1 hw).1 ((hW w).1 hw).2
          exact ⟨v, (hW v).2 ⟨hv, e2⟩, e1⟩
        intro k hk
        exact ((hW k).1 (hWK ▸ hk)).2
      have toD : ∀ k ∈ N a, k ≠ b → a ∈ N d ∧ k ∈ N d := by
        intro k hk hkb
        have hkK := NaK k hk
        have hnp : ¬ Pair a b a d a k := by
          intro hp
          rcases H.pa (pair_symm hp) (fun e => H.aK (e ▸ hkK)) with e | e
          · exact hkb e
          · exact hdK (e ▸ hkK)
        rcases H.cov2 H.aZ H.aK hkK hk hnp with ⟨w, hw, -, e⟩ | ⟨v, -, hvK, hva, hp, hav, hkv⟩
        · exact absurd ((hall w hw).symm.trans e) H.ad.symm
        · rcases H.pa hp hva with e | e
          · exact absurd (e ▸ hbK) hvK
          · exact e ▸ ⟨hav, hkv⟩
      have hc : 2 ≤ ((N a).erase b).card := by
        have := H.h.deg3 a (hZ.1 H.aZ).2.2
        have := Finset.pred_card_le_card_erase (s := N a) (a := b)
        omega
      obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.1 hc
      rw [Finset.mem_erase] at hk1 hk2
      obtain ⟨had', hk1d⟩ := toD k1 hk1.2 hk1.1
      obtain ⟨-, hk2d⟩ := toD k2 hk2.2 hk2.1
      have hk1K := NaK k1 hk1.2
      have hk2K := NaK k2 hk2.2
      exact H.h.four (hZ.1 H.dZ).2.2 hsd had' hk1d hk2d (hZ.1 H.aZ).2.1.symm hk12
        (fun e => hsZ (e ▸ H.kZ hk1K)) (fun e => hsZ (e ▸ H.kZ hk2K)) (fun e => H.aK (e ▸ hk1K))
        (fun e => H.aK (e ▸ hk2K))
    · push Not at hex

      obtain ⟨y, hy, hyK⟩ : ∃ y ∈ N d, y ∈ K := by
        by_contra hcon
        push Not at hcon
        have e1 : y1 = a := (off y1 hy1Z (hcon y1 hy1)).resolve_right (fun e => H.loopZ H.dZ (e ▸ hy1))
        have e2 : y2 = a := (off y2 hy2Z (hcon y2 hy2)).resolve_right (fun e => H.loopZ H.dZ (e ▸ hy2))
        exact hy12 (e1.trans e2.symm)
      rcases H.cov2 H.dZ hdK hyK hy (fun hp => npd y hyK (pair_symm hp)) with ⟨w, hw, -, e⟩ | ⟨v, -, -, hvd, hp, hdv, -⟩
      · exact hex w hw e
      · exact had (H.pd hp hvd ▸ hdv)

  have hda : a ∉ N d := fun h => H.n3ad hdK had h
  have hy1K : y1 ∈ K := by
    by_contra h
    rcases off y1 hy1Z h with e | e
    · exact hda (e ▸ hy1)
    · exact H.loopZ H.dZ (e ▸ hy1)
  have hy2K : y2 ∈ K := by
    by_contra h
    rcases off y2 hy2Z h with e | e
    · exact hda (e ▸ hy2)
    · exact H.loopZ H.dZ (e ▸ hy2)
  have hc : 2 ≤ ((N a).erase d).card := by
    have := H.h.deg3 a (hZ.1 H.aZ).2.2
    have := Finset.pred_card_le_card_erase (s := N a) (a := d)
    omega
  obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.1 hc
  rw [Finset.mem_erase] at he1 he2
  have aOut' : ∀ w ∈ N a, w = d ∨ w = e1 ∨ w = e2 := by
    intro w hw
    by_contra hcon
    simp only [not_or] at hcon
    exact H.h.four (hZ.1 H.aZ).2.2 had he1.2 he2.2 hw (Ne.symm he1.1) (Ne.symm hcon.2.2) (Ne.symm he2.1)
      (Ne.symm hcon.1) he12 (Ne.symm hcon.2.1)

  have typ : ∀ k ∈ K, ((k = e1 ∨ k = e2) ∧ (nx k = e1 ∨ nx k = e2)) ∨ ((k = y1 ∨ k = y2) ∧ (nx k = y1 ∨ nx k = y2)) := by
    intro k hk
    have hnK := (H.form k hk).1
    obtain ⟨v, hvK, hv, hkv, hnv⟩ := H.cov hk
    rcases hv with rfl | rfl | rfl
    · left
      exact ⟨(aOut' k hkv).resolve_left (fun e => hdK (e ▸ hk)), (aOut' _ hnv).resolve_left (fun e => hdK (e ▸ hnK))⟩
    · exact absurd hbK hvK
    · right
      exact ⟨dOut k hkv (H.kZ hk), dOut _ hnv (H.kZ hnK)⟩
  have three : ∀ k1 ∈ K, ∀ k2 ∈ K, ∀ k3 ∈ K, k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 → False := by
    intro k1 h1 k2 h2 k3 h3 n12 n13 n23
    rcases typ k1 h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases typ k2 h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases typ k3 h3 with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · rcases two_in_pair H.toNK h1 h2 n12 a1 a2 b1 b2 k3 h3 with e | e
      · exact n13 e.symm
      · exact n23 e.symm
    · rcases two_in_pair H.toNK h1 h2 n12 a1 a2 b1 b2 k3 h3 with e | e
      · exact n13 e.symm
      · exact n23 e.symm
    · rcases two_in_pair H.toNK h1 h3 n13 a1 a2 c1 c2 k2 h2 with e | e
      · exact n12 e.symm
      · exact n23 e
    · rcases two_in_pair H.toNK h2 h3 n23 b1 b2 c1 c2 k1 h1 with e | e
      · exact n12 e
      · exact n13 e
    · rcases two_in_pair H.toNK h2 h3 n23 b1 b2 c1 c2 k1 h1 with e | e
      · exact n12 e
      · exact n13 e
    · rcases two_in_pair H.toNK h1 h3 n13 a1 a2 c1 c2 k2 h2 with e | e
      · exact n12 e.symm
      · exact n23 e
    · rcases two_in_pair H.toNK h1 h2 n12 a1 a2 b1 b2 k3 h3 with e | e
      · exact n13 e.symm
      · exact n23 e.symm
    · rcases two_in_pair H.toNK h1 h2 n12 a1 a2 b1 b2 k3 h3 with e | e
      · exact n13 e.symm
      · exact n23 e.symm
  have hnbK := (H.form b hbK).1
  have hnb : nx b ≠ b := fun e => H.loopZ H.bZ (by
    have := H.nxN hbK
    rwa [e] at this)
  refine ⟨nx b, H.kZ hnbK, fun e => H.aK (e ▸ hnbK), hnb, fun e => hdK (e ▸ hnbK), ?_⟩
  intro z hz
  by_cases hzK : z ∈ K
  · by_contra hcon
    simp only [not_or] at hcon
    exact three b hbK (nx b) hnbK z hzK (Ne.symm hnb) (Ne.symm hcon.2.1) (Ne.symm hcon.2.2.2)
  · rcases off z hz hzK with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))

private theorem wm__gh_jkivilin_36545d7c_18 : True := trivial

theorem split4 (H : NK1 S N s t a b d K nx sp) {x y z w : V} (hx : x ∈ N s) (hz : z ∈ N t)
    (hxy : y ∈ N x) (hyx : x ∈ N y ∨ s ∈ N y) (hzw : w ∈ N z) (hwz : z ∈ N w ∨ t ∈ N w)
    (hxZ : x ∈ Zs S s t) (hyZ : y ∈ Zs S s t) (hzZ : z ∈ Zs S s t) (hwZ : w ∈ Zs S s t)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) : False := by
  have hZ := @Min.Zmem V _ S N s t a b a d H.h
  apply H.h.no
  refine ⟨{s, x, y}, {t, z, w}, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rintro v (rfl | rfl | rfl)
    · exact H.h.sS
    · exact (hZ.1 hxZ).2.2
    · exact (hZ.1 hyZ).2.2
  · rintro v (rfl | rfl | rfl)
    · exact H.h.tS
    · exact (hZ.1 hzZ).2.2
    · exact (hZ.1 hwZ).2.2
  · rw [Set.disjoint_left]
    rintro v (rfl | rfl | rfl) (e | e | e)
    · exact H.h.st e
    · exact (hZ.1 hzZ).2.1 e.symm
    · exact (hZ.1 hwZ).2.1 e.symm
    · exact (hZ.1 hxZ).1 e
    · exact hxz e
    · exact hxw e
    · exact (hZ.1 hyZ).1 e
    · exact hyz e
    · exact hyw e
  · rintro v (rfl | rfl | rfl)
    · exact ⟨x, hx, by simp⟩
    · exact ⟨y, hxy, by simp⟩
    · rcases hyx with h | h
      · exact ⟨x, h, by simp⟩
      · exact ⟨s, h, by simp⟩
  · rintro v (rfl | rfl | rfl)
    · exact ⟨z, hz, by simp⟩
    · exact ⟨w, hzw, by simp⟩
    · rcases hwz with h | h
      · exact ⟨z, h, by simp⟩
      · exact ⟨t, h, by simp⟩

omit [DecidableEq V] in

theorem four_prop1 {ba bd bv da db dv va vb vd vs vt : Prop}
    (b1 : ba ∨ bd) (b2 : ba ∨ bv) (b3 : bd ∨ bv) (d1 : da ∨ db) (d2 : da ∨ dv) (d3 : db ∨ dv)
    (v1 : va ∨ vb) (v2 : va ∨ vd) (v3 : vb ∨ vd) (v4 : va ∨ vs ∨ vt)
    (Q1 : ¬ (ba ∧ dv ∧ (vd ∨ vt))) (Q2 : ¬ ((va ∨ vs) ∧ db)) (Q3 : ¬ (bv ∧ (vb ∨ vs) ∧ da))
    (Q4 : ¬ (bd ∧ (va ∨ vt))) : False := by
  by_cases hdb : db
  · have nva : ¬ va := fun h => Q2 ⟨Or.inl h, hdb⟩
    have nvs : ¬ vs := fun h => Q2 ⟨Or.inr h, hdb⟩
    have hvb := v1.resolve_left nva
    have hvd := v2.resolve_left nva
    have hvt : vt := (v4.resolve_left nva).resolve_left nvs
    have nbd : ¬ bd := fun h => Q4 ⟨h, Or.inr hvt⟩
    have hbv := b3.resolve_left nbd
    have hba := b1.resolve_right nbd
    have ndv : ¬ dv := fun h => Q1 ⟨hba, h, Or.inl hvd⟩
    have nda : ¬ da := fun h => Q3 ⟨hbv, Or.inl hvb, h⟩
    exact d2.elim nda ndv
  · have hda := d1.resolve_right hdb
    have hdv := d3.resolve_left hdb
    by_cases hba : ba
    · by_cases hbd : bd
      · exact v2.elim (fun h => Q4 ⟨hbd, Or.inl h⟩) (fun h => Q1 ⟨hba, hdv, Or.inl h⟩)
      · have hbv := b3.resolve_left hbd
        exact v3.elim (fun h => Q3 ⟨hbv, Or.inl h, hda⟩) (fun h => Q1 ⟨hba, hdv, Or.inl h⟩)
    · have hbd := b1.resolve_left hba
      have hbv := b2.resolve_left hba
      exact v1.elim (fun h => Q4 ⟨hbd, Or.inl h⟩) (fun h => Q3 ⟨hbv, Or.inl h, hda⟩)

theorem four_split (H : NK1 S N s t a b d K nx sp) {v : V} (hvZ : v ∈ Zs S s t) (hva : v ≠ a) (hvb : v ≠ b)
    (hvd : v ≠ d) (hall : ∀ z ∈ Zs S s t, z = a ∨ z = b ∨ z = d ∨ z = v) : False := by
  classical
  have hZ := @Min.Zmem V _ S N s t a b a d H.h
  have ab := H.ab; have ad := H.ad; have bd := H.bd
  have offZ : ∀ x ∈ Zs S s t, ∀ w ∈ N x, w ∉ Zs S s t → w = s ∨ w = t := by
    intro x hx w hw hwZ
    by_contra hcon
    rw [not_or] at hcon
    exact hwZ (hZ.2 ⟨hcon.2, hcon.1, H.h.gr.sub x (hZ.1 hx).2.2 hw⟩)
  have c4 : ∀ hm o1 o2 o3 : V, ({hm, o1, o2, o3} : Finset V).card ≤ 4 := fun hm o1 o2 o3 =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have da' := H.h.deg3 a (hZ.1 H.aZ).2.2
  have db' := H.h.deg3 b (hZ.1 H.bZ).2.2
  have dd' := H.h.deg3 d (hZ.1 H.dZ).2.2
  have dv' := H.h.deg3 v (hZ.1 hvZ).2.2

  have Na : N a ⊆ {b, d, v} := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hall w (H.aOut hw) with e | e | e | e
    · exact absurd (e ▸ hw) (H.loopZ H.aZ)
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  have Naeq : N a = {b, d, v} := by
    apply Finset.eq_of_subset_of_card_le Na
    have : ({b, d, v} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  have hab : b ∈ N a := by rw [Naeq]; simp
  have had : d ∈ N a := by rw [Naeq]; simp
  have hav : v ∈ N a := by rw [Naeq]; simp
  have Nb : N b ⊆ {t, a, d, v} := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hwZ : w ∈ Zs S s t
    · rcases hall w hwZ with e | e | e | e
      · exact Or.inr (Or.inl e)
      · exact absurd (e ▸ hw) (H.loopZ H.bZ)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inl ((offZ b H.bZ w hw hwZ).resolve_left (fun e => H.sb (e ▸ hw)))
  have Nd : N d ⊆ {s, a, b, v} := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_19
    by_cases hwZ : w ∈ Zs S s t
    · rcases hall w hwZ with e | e | e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact absurd (e ▸ hw) (H.loopZ H.dZ)
      · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inl ((offZ d H.dZ w hw hwZ).resolve_right (fun e => H.td (e ▸ hw)))
  have ta : t ≠ a := (hZ.1 H.aZ).1.symm
  have tdn : t ≠ d := (hZ.1 H.dZ).1.symm
  have tv : t ≠ v := (hZ.1 hvZ).1.symm
  have sna : s ≠ a := (hZ.1 H.aZ).2.1.symm
  have snb : s ≠ b := (hZ.1 H.bZ).2.1.symm
  have snv : s ≠ v := (hZ.1 hvZ).2.1.symm
  have mb := fun (e1 e2 : V) (h1 : e1 ∈ ({t, a, d, v} : Finset V)) (h2 : e2 ∈ ({t, a, d, v} : Finset V))
    (hne : e1 ≠ e2) => NK0.miss_one Nb (c4 _ _ _ _) db' h1 h2 hne
  have md := fun (e1 e2 : V) (h1 : e1 ∈ ({s, a, b, v} : Finset V)) (h2 : e2 ∈ ({s, a, b, v} : Finset V))
    (hne : e1 ≠ e2) => NK0.miss_one Nd (c4 _ _ _ _) dd' h1 h2 hne

  have vOut : ∀ w ∈ N v, w ∈ Zs S s t → w = a ∨ w = b ∨ w = d := by
    intro w hw hwZ
    rcases hall w hwZ with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
    · exact absurd (e ▸ hw) (H.loopZ hvZ)
  obtain ⟨y, hy, y', hy', hyy', hyZ, hy'Z⟩ := H.two hvZ
  have v1 : a ∈ N v ∨ b ∈ N v := by
    rcases vOut y hy hyZ with e | e | e <;> rcases vOut y' hy' hy'Z with e' | e' | e'
    all_goals first
      | exact Or.inl (e ▸ hy)
      | exact Or.inl (e' ▸ hy')
      | exact Or.inr (e ▸ hy)
      | exact Or.inr (e' ▸ hy')
      | exact absurd (e.trans e'.symm) hyy'
  have v2 : a ∈ N v ∨ d ∈ N v := by
    rcases vOut y hy hyZ with e | e | e <;> rcases vOut y' hy' hy'Z with e' | e' | e'
    all_goals first
      | exact Or.inl (e ▸ hy)
      | exact Or.inl (e' ▸ hy')
      | exact Or.inr (e ▸ hy)
      | exact Or.inr (e' ▸ hy')
      | exact absurd (e.trans e'.symm) hyy'
  have v3 : b ∈ N v ∨ d ∈ N v := by
    rcases vOut y hy hyZ with e | e | e <;> rcases vOut y' hy' hy'Z with e' | e' | e'
    all_goals first
      | exact Or.inl (e ▸ hy)
      | exact Or.inl (e' ▸ hy')
      | exact Or.inr (e ▸ hy)
      | exact Or.inr (e' ▸ hy')
      | exact absurd (e.trans e'.symm) hyy'
  have v4 : a ∈ N v ∨ s ∈ N v ∨ t ∈ N v := by
    by_contra hcon
    simp only [not_or] at hcon
    have hsub : N v ⊆ {b, d} := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hwZ : w ∈ Zs S s t
      · rcases vOut w hw hwZ with e | e | e
        · exact absurd (e ▸ hw) hcon.1
        · exact Or.inl e
        · exact Or.inr e
      · rcases offZ v hvZ w hw hwZ with e | e
        · exact absurd (e ▸ hw) hcon.2.1
        · exact absurd (e ▸ hw) hcon.2.2
    have := Finset.card_le_card hsub
    have h2 : ({b, d} : Finset V).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    omega
  have Q1 : ¬ (a ∈ N b ∧ v ∈ N d ∧ (d ∈ N v ∨ t ∈ N v)) := fun h =>
    H.split4 H.haN H.hdN hab (Or.inl h.1) h.2.1 h.2.2 H.aZ H.bZ H.dZ hvZ ad (Ne.symm hva) bd (Ne.symm hvb)
  have Q2 : ¬ ((a ∈ N v ∨ s ∈ N v) ∧ b ∈ N d) := fun h =>
    H.split4 H.haN H.hdN hav h.1 h.2 (mb d t (by simp) (by simp) tdn.symm) H.aZ hvZ H.dZ H.bZ ad ab hvd hvb
  have Q3 : ¬ (v ∈ N b ∧ (b ∈ N v ∨ s ∈ N v) ∧ a ∈ N d) := fun h =>
    H.split4 H.hbN H.haN' h.1 h.2.1 had (Or.inl h.2.2) H.bZ hvZ H.aZ H.dZ ab.symm bd hva hvd
  have Q4 : ¬ (d ∈ N b ∧ (a ∈ N v ∨ t ∈ N v)) := fun h =>
    H.split4 H.hbN H.haN' h.1 (md b s (by simp) (by simp) snb.symm) hav h.2 H.bZ H.dZ H.aZ hvZ ab.symm
      (Ne.symm hvb) ad.symm (Ne.symm hvd)
  exact four_prop1 (mb a d (by simp) (by simp) ad) (mb a v (by simp) (by simp) (Ne.symm hva))
    (mb d v (by simp) (by simp) (Ne.symm hvd)) (md a b (by simp) (by simp) ab)
    (md a v (by simp) (by simp) (Ne.symm hva)) (md b v (by simp) (by simp) (Ne.symm hvb)) v1 v2 v3 v4 Q1 Q2 Q3 Q4

end NK1

private theorem wm__gh_jkivilin_36545d7c_19 : True := trivial

theorem caseN_none_shared {S : Finset V} {N : V → Finset V} {s t a b c d : V} (h : Min S N s t a b c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hN : CaseN S N s t a b c d) : False := by
  classical
  have hZ := @Min.Zmem V _ S N s t a b c d h
  have h3 : ({t, a, b} : Finset V).card = 3 := by rw [← h.Ns]; exact h.deg3 s h.sS
  have h3' : ({s, c, d} : Finset V).card = 3 := by rw [← h.Nt]; exact h.deg3 t h.tS
  have hab : a ≠ b := by
    rintro rfl
    have : ({t, a, a} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le t ({a} : Finset V)
    omega
  have hcd : c ≠ d := by
    rintro rfl
    have : ({s, c, c} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le s ({c} : Finset V)
    omega
  have haN : a ∈ N s := by rw [h.Ns]; simp
  have hbN : b ∈ N s := by rw [h.Ns]; simp
  have hcN : c ∈ N t := by rw [h.Nt]; simp
  have hdN : d ∈ N t := by rw [h.Nt]; simp
  have mem : ∀ x, x ∈ N s → x ≠ t → x ∈ Zs S s t := fun x hx hxt =>
    hZ.2 ⟨hxt, fun e => h.gr.loop s h.sS (e ▸ hx), h.gr.sub s h.sS hx⟩
  have mem' : ∀ x, x ∈ N t → x ≠ s → x ∈ Zs S s t := fun x hx hxs =>
    hZ.2 ⟨fun e => h.gr.loop t h.tS (e ▸ hx), hxs, h.gr.sub t h.tS hx⟩
  have hta : a ≠ t := by
    rintro rfl
    have : ({a, a, b} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le a ({b} : Finset V)
    omega
  have htb : b ≠ t := by
    rintro rfl
    have : ({b, a, b} : Finset V).card ≤ 2 := by
      rw [show ({b, a, b} : Finset V) = {a, b} by ext x; simp <;> tauto]
      exact (Finset.card_insert_le a ({b} : Finset V)).trans (by simp)
    omega
  have hsc : c ≠ s := by
    rintro rfl
    have : ({c, c, d} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le c ({d} : Finset V)
    omega
  have hsd : d ≠ s := by
    rintro rfl
    have : ({d, c, d} : Finset V).card ≤ 2 := by
      rw [show ({d, c, d} : Finset V) = {c, d} by ext x; simp <;> tauto]
      exact (Finset.card_insert_le c ({d} : Finset V)).trans (by simp)
    omega
  have haZ := mem a haN hta
  have hbZ := mem b hbN htb
  have hcZ := mem' c hcN hsc
  have hdZ := mem' d hdN hsd
  have hns : a ∉ N t ∨ b ∉ N t := by
    left
    rw [h.Nt]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hZ.1 haZ).2.1, hac, had⟩
  obtain ⟨K, nx, sp, H⟩ := exists_NK h hN hns
  have H0 : NK0 S N s t a b c d K nx sp := ⟨H, hab, hac, had, hbc, hbd, hcd, haZ, hbZ, hcZ, hdZ⟩
  refine H0.four_split (fun z hz => ?_)
  by_cases hzK : z ∈ K
  · exact H0.K_special z hzK
  · exact H0.special_off hz hzK

theorem caseN_one_shared {S : Finset V} {N : V → Finset V} {s t a b d : V} (h : Min S N s t a b a d)
    (hbd : b ≠ d) (hN : CaseN S N s t a b a d) : False := by
  classical
  have hZ := @Min.Zmem V _ S N s t a b a d h
  have h3 : ({t, a, b} : Finset V).card = 3 := by rw [← h.Ns]; exact h.deg3 s h.sS
  have h3' : ({s, a, d} : Finset V).card = 3 := by rw [← h.Nt]; exact h.deg3 t h.tS
  have hab : a ≠ b := by
    rintro rfl
    have : ({t, a, a} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le t ({a} : Finset V)
    omega
  have had : a ≠ d := by
    rintro rfl
    have : ({s, a, a} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le s ({a} : Finset V)
    omega
  have haN : a ∈ N s := by rw [h.Ns]; simp
  have hbN : b ∈ N s := by rw [h.Ns]; simp
  have hdN : d ∈ N t := by rw [h.Nt]; simp
  have hta : a ≠ t := by
    rintro rfl
    have : ({a, a, b} : Finset V).card ≤ 2 := by
      simpa using Finset.card_insert_le a ({b} : Finset V)
    omega
  have htb : b ≠ t := by
    rintro rfl
    have : ({b, a, b} : Finset V).card ≤ 2 := by
      rw [show ({b, a, b} : Finset V) = {a, b} by ext x; simp <;> tauto]
      exact (Finset.card_insert_le a ({b} : Finset V)).trans (by simp)
    omega
  have hsd : d ≠ s := by
    rintro rfl
    have : ({d, a, d} : Finset V).card ≤ 2 := by
      rw [show ({d, a, d} : Finset V) = {a, d} by ext x; simp <;> tauto]
      exact (Finset.card_insert_le a ({d} : Finset V)).trans (by simp)
    omega
  have haZ : a ∈ Zs S s t := hZ.2 ⟨hta, fun e => h.gr.loop s h.sS (e ▸ haN), h.gr.sub s h.sS haN⟩
  have hbZ : b ∈ Zs S s t := hZ.2 ⟨htb, fun e => h.gr.loop s h.sS (e ▸ hbN), h.gr.sub s h.sS hbN⟩
  have hdZ : d ∈ Zs S s t := hZ.2 ⟨fun e => h.gr.loop t h.tS (e ▸ hdN), hsd, h.gr.sub t h.tS hdN⟩
  have hns : a ∉ N t ∨ b ∉ N t := by
    right
    rw [h.Nt]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hZ.1 hbZ).2.1, hab.symm, hbd⟩
  obtain ⟨K, nx, sp, H⟩ := exists_NK h hN hns
  have H1 : NK1 S N s t a b d K nx sp := ⟨H, hab, had, hbd, haZ, hbZ, hdZ⟩
  by_cases hbK : b ∈ K <;> by_cases hdK : d ∈ K
  · obtain ⟨v, hvZ, hva, hvb, hvd, hall⟩ := H1.s1 hbK hdK
    exact H1.four_split hvZ hva hvb hvd hall
  · obtain ⟨v, hvZ, hva, hvb, hvd, hall⟩ := H1.s2 hbK hdK
    exact H1.four_split hvZ hva hvb hvd hall
  · obtain ⟨v, hvZ, hva, hvd, hvb, hall⟩ := H1.symm.s2 hdK hbK
    rw [Zs_comm] at hvZ hall
    exact H1.four_split hvZ hva hvb hvd (fun z hz => by
      rcases hall z hz with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr e)))
  · exact H1.s3 hbK hdK

end TwoWalkers

namespace TwoWalkers

variable {V : Type*} [DecidableEq V]

section
variable {S : Finset V} {N : V → Finset V} {s t a b d : V}

theorem E1.BZ (h : E1 S N s t a b d) : ({a, b, d} : Set V) ⊆ Zs S s t := by
  obtain ⟨⟨aS, bS, dS⟩, ⟨hsa, hsb, hsd, hta, htb, htd, hab, had⟩, -⟩ := h.min.one h.bd
  rintro v (rfl | rfl | rfl)
  · exact h.min.Zmem.2 ⟨hta.symm, hsa.symm, aS⟩
  · exact h.min.Zmem.2 ⟨htb.symm, hsb.symm, bS⟩
  · exact h.min.Zmem.2 ⟨htd.symm, hsd.symm, dS⟩

theorem E1.a3 (h : E1 S N s t a b d) : ∃ z ∈ N a, z ∈ Zs S s t ∧ z ∉ ({a, b, d} : Set V) := by
  obtain ⟨⟨aS, bS, dS⟩, ⟨hsa, hsb, hsd, hta, htb, htd, hab, had⟩, sNa, sNb, tNa, tNd⟩ := h.min.one h.bd
  obtain ⟨z, hz, hzb, hzd⟩ := third (h.min.deg3 a aS) b d
  refine ⟨z, hz, h.min.Zmem.2 ⟨fun e => tNa (e ▸ hz), fun e => sNa (e ▸ hz), h.min.gr.sub a aS hz⟩, ?_⟩
  rintro (e | e | e)
  · exact h.min.gr.loop a aS (e ▸ hz)
  · exact hzb e
  · exact hzd e

theorem E1.noba (h : E1 S N s t a b d) : a ∉ N b := by
  intro hba
  obtain ⟨⟨aS, bS, dS⟩, ⟨hsa, hsb, hsd, hta, htb, htd, hab, had⟩, sNa, sNb, tNa, tNd⟩ := h.min.one h.bd
  have hbd := h.bd
  have as : a ∈ N s := by simp [h.min.Ns]
  have bs : b ∈ N s := by simp [h.min.Ns]
  have at' : a ∈ N t := by simp [h.min.Nt]
  have dt : d ∈ N t := by simp [h.min.Nt]
  by_cases hd : ∃ w ∈ N d, w ∈ Zs S s t ∧ w ∉ ({a, b, d} : Set V)
  · obtain ⟨w, hw, hwR⟩ := hd
    refine h.min.coreSplit' {a, b, d} h.BZ h.thick {a, b} {d} ?_ ?_ ?_ ⟨a, as, Or.inl rfl⟩ ⟨d, dt, rfl⟩ ?_ ?_
    · rintro v (e | e)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rintro v e; exact Or.inr (Or.inr e)
    · rintro v (e | e) e'
      · exact had (e.symm.trans e')
      · exact hbd (Eq.trans (Eq.symm e) e')
    · rintro v (e | e)
      · exact ⟨b, by rw [e]; exact h.ab, Or.inl (Or.inr rfl)⟩
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_20
      · exact ⟨a, by rw [Set.mem_singleton_iff.1 e]; exact hba, Or.inl (Or.inl rfl)⟩
    · rintro v e
      exact ⟨w, by rw [Set.mem_singleton_iff.1 e]; exact hw, Or.inr (Or.inl hwR)⟩
  have hd3 : a ∈ N d ∧ b ∈ N d ∧ s ∈ N d := by
    apply all_three (h.min.deg3 d dS)
    intro w hw
    by_contra hcon
    push Not at hcon
    refine hd ⟨w, hw, h.min.Zmem.2 ⟨fun e => tNd (e ▸ hw), hcon.2.2, h.min.gr.sub d dS hw⟩, ?_⟩
    rintro (e | e | e)
    · exact hcon.1 e
    · exact hcon.2.1 e
    · exact h.min.gr.loop d dS (e ▸ hw)
  by_cases hb : ∃ w ∈ N b, w ∈ Zs S s t ∧ w ∉ ({a, b, d} : Set V)
  · obtain ⟨w, hw, hwR⟩ := hb
    refine h.min.coreSplit {a, b, d} h.BZ h.thick {b} {a, d} ?_ ?_ ?_ ⟨b, bs, rfl⟩ ⟨a, at', Or.inl rfl⟩ ?_ ?_
    · rintro v e; exact Or.inr (Or.inl e)
    · rintro v (e | e)
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
    · rintro v e (e' | e')
      · exact hab (Eq.trans (Eq.symm e') e)
      · exact hbd (Eq.trans (Eq.symm e) e')
    · rintro v e
      exact ⟨w, by rw [Set.mem_singleton_iff.1 e]; exact hw, Or.inr (Or.inl hwR)⟩
    · rintro v (e | e)
      · exact ⟨d, by rw [e]; exact h.ad, Or.inl (Or.inr rfl)⟩
      · exact ⟨a, by rw [Set.mem_singleton_iff.1 e]; exact hd3.1, Or.inl (Or.inl rfl)⟩
  have hb3 : a ∈ N b ∧ d ∈ N b ∧ t ∈ N b := by
    apply all_three (h.min.deg3 b bS)
    intro w hw
    by_contra hcon
    push Not at hcon
    refine hb ⟨w, hw, h.min.Zmem.2 ⟨hcon.2.2, fun e => sNb (e ▸ hw), h.min.gr.sub b bS hw⟩, ?_⟩
    rintro (e | e | e)
    · exact hcon.1 e
    · exact h.min.gr.loop b bS (e ▸ hw)
    · exact hcon.2.1 e
  obtain ⟨z, hz, hzR⟩ := h.a3
  refine h.min.coreSplit {a, b, d} h.BZ h.thick {a} {d, b} ?_ ?_ ?_ ⟨a, as, rfl⟩ ⟨d, dt, Or.inl rfl⟩ ?_ ?_
  · rintro v e; exact Or.inl e
  · rintro v (e | e)
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)
  · rintro v e (e' | e')
    · exact had (Eq.trans (Eq.symm e) e')
    · exact hab (Eq.trans (Eq.symm e) e')
  · rintro v e
    exact ⟨z, by rw [Set.mem_singleton_iff.1 e]; exact hz, Or.inr (Or.inl hzR)⟩
  · rintro v (e | e)
    · exact ⟨b, by rw [e]; exact hd3.2.1, Or.inl (Or.inr rfl)⟩
    · exact ⟨t, by rw [Set.mem_singleton_iff.1 e]; exact hb3.2.2, Or.inr rfl⟩

private theorem wm__gh_jkivilin_36545d7c_20 : True := trivial

theorem E1.impossible_bd (h : E1 S N s t a b d) (hbNd : d ∈ N b) : False := by
  classical
  obtain ⟨⟨aS, bS, dS⟩, ⟨hsa, hsb, hsd, hta, htb, htd, hab, had⟩, sNa, sNb, tNa, tNd⟩ := h.min.one h.bd
  have hbd := h.bd
  have hm := h.min
  have as : a ∈ N s := by simp [hm.Ns]
  have bs : b ∈ N s := by simp [hm.Ns]
  have ts : t ∈ N s := by simp [hm.Ns]
  have at' : a ∈ N t := by simp [hm.Nt]
  have dt : d ∈ N t := by simp [hm.Nt]
  have aNb := h.noba
  have aNd := h.symm.noba
  obtain ⟨z3, hz3, hz3R⟩ := h.a3
  let R : Set V := {v | v ∈ Zs S s t ∧ v ∉ ({a, b, d} : Set V)}
  have Rdef : ∀ v, v ∈ R ↔ v ∈ S ∧ v ≠ s ∧ v ≠ t ∧ v ≠ a ∧ v ≠ b ∧ v ≠ d := by
    intro v
    simp only [R, Set.mem_ofPred_eq, hm.Zmem, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    tauto
  have RS : ∀ v ∈ R, v ∈ S := fun v hv => ((Rdef v).1 hv).1

  have bNd : b ∉ N d := by
    intro hdb
    refine hm.coreSplit {a, b, d} h.BZ h.thick {a} {d, b} ?_ ?_ ?_ ⟨a, as, rfl⟩ ⟨d, dt, Or.inl rfl⟩ ?_ ?_
    · rintro v e; exact Or.inl e
    · rintro v (e | e)
      · exact Or.inr (Or.inr e)
      · exact Or.inr (Or.inl e)
    · rintro v e (e' | e')
      · exact had (Eq.trans (Eq.symm e) e')
      · exact hab (Eq.trans (Eq.symm e) e')
    · rintro v e
      exact ⟨z3, by rw [Set.mem_singleton_iff.1 e]; exact hz3, Or.inr (Or.inl hz3R)⟩
    · rintro v (e | e)
      · exact ⟨b, by rw [e]; exact hdb, Or.inl (Or.inr rfl)⟩
      · exact ⟨d, by rw [Set.mem_singleton_iff.1 e]; exact hbNd, Or.inl (Or.inl rfl)⟩

  have sNd : s ∉ N d := by
    intro hds
    refine hm.coreSplit' {a, b, d} h.BZ h.thick {b, d} {a} ?_ ?_ ?_ ⟨b, bs, Or.inl rfl⟩ ⟨a, at', rfl⟩ ?_ ?_
    · rintro v (e | e)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
    · rintro v e; exact Or.inl e
    · rintro v (e' | e') e
      · exact hab (Eq.trans (Eq.symm e) e')
      · exact had (Eq.trans (Eq.symm e) e')
    · rintro v (e | e)
      · exact ⟨d, by rw [e]; exact hbNd, Or.inl (Or.inr rfl)⟩
      · exact ⟨s, by rw [Set.mem_singleton_iff.1 e]; exact hds, Or.inr rfl⟩
    · rintro v e
      exact ⟨z3, by rw [Set.mem_singleton_iff.1 e]; exact hz3, Or.inr (Or.inl hz3R)⟩
  have Nd : ∀ w ∈ N d, w ∈ R := fun w hw => (Rdef w).2 ⟨hm.gr.sub d dS hw, fun e => sNd (e ▸ hw), fun e => tNd (e ▸ hw),
    fun e => aNd (e ▸ hw), fun e => bNd (e ▸ hw), fun e => hm.gr.loop d dS (e ▸ hw)⟩
  have z3R : z3 ∈ R := hz3R
  have z3' := (Rdef z3).1 z3R
  have Na : N a = {b, d, z3} := eq_three (hm.deg3 a aS) h.ab h.ad hz3 hbd z3'.2.2.2.2.1.symm z3'.2.2.2.2.2.symm
  have bout : ∀ w ∈ N b, w = d ∨ w = t ∨ w ∈ R := by
    intro w hw
    by_contra hcon
    push Not at hcon
    exact hcon.2.2 ((Rdef w).2 ⟨hm.gr.sub b bS hw, fun e => sNb (e ▸ hw), hcon.2.1, fun e => aNb (e ▸ hw),
      fun e => hm.gr.loop b bS (e ▸ hw), hcon.1⟩)
  have inS : ∀ v ∈ S, v = s ∨ v = t ∨ v = a ∨ v = b ∨ v = d ∨ v ∈ R := by
    intro v hv
    by_contra hc
    push Not at hc
    exact hc.2.2.2.2.2 ((Rdef v).2 ⟨hv, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
  have sR : s ∉ R := fun hv => ((Rdef s).1 hv).2.1 rfl
  have tR : t ∉ R := fun hv => ((Rdef t).1 hv).2.2.1 rfl
  have aR : a ∉ R := fun hv => ((Rdef a).1 hv).2.2.2.1 rfl
  have bR : b ∉ R := fun hv => ((Rdef b).1 hv).2.2.2.2.1 rfl
  have dR : d ∉ R := fun hv => ((Rdef d).1 hv).2.2.2.2.2 rfl
  have thick : ∀ r ∈ R, ∀ x ∈ N r, ∀ y ∈ N r, (x = a ∨ x = b ∨ x = d) → (y = a ∨ y = b ∨ y = d) → x = y :=
    fun r hr x hx y hy hx' hy' => h.thick r hr.1 hr.2 x hx y hy hx' hy'
  have domi := dominator S N hm.gr hm.ih s t hm.sS hm.tS hm.st ts hm.no
  have cov := cover S N hm.gr hm.ih s t hm.sS hm.tS hm.st hm.no

  have toS : ∀ w ∈ S, s ∈ N w → w = t ∨ w ∈ R := by
    intro w hw hsw
    rcases inS w hw with e | e | e | e | e | e
    · exact absurd (e ▸ hsw) (hm.gr.loop s hm.sS)
    · exact Or.inl e
    · exact absurd (e ▸ hsw) sNa
    · exact absurd (e ▸ hsw) sNb
    · exact absurd (e ▸ hsw) sNd
    · exact Or.inr e

  have two : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ s ∈ N x ∧ s ∈ N y := by
    obtain ⟨x, hxS, hxs, hxb, hsx, hbx⟩ := cov s b hm.sS bs (fun e => htb e.2.symm) (fun e => hm.st e.1)
    have hxR : x ∈ R := by
      rcases toS x hxS hsx with e | e
      · rw [e, hm.Nt] at hbx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbx
        rcases hbx with e | e | e
        · exact absurd e hsb.symm
        · exact absurd e hab.symm
        · exact absurd e hbd
      · exact e
    obtain ⟨w, hwS, hwx, hws, hxw, hsw⟩ := cov x s hxS hsx (fun e => hxs e.1) (fun e => tR (e.1 ▸ hxR))
    refine ⟨x, hxR, w, ?_, hwx.symm, hsx, hsw⟩
    rcases toS w hwS hsw with e | e
    · rw [e, hm.Nt] at hxw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxw
      rcases hxw with e | e | e
      · exact absurd e hxs
      · exact absurd (e ▸ hxR) aR
      · exact absurd (e ▸ hxR) dR
    · exact e

  have reach : ∀ r ∈ R, ∃ p, (p = z3 ∨ p = d) ∧ Go (Shape.A N d R) Set.univ p r := by
    intro r hr
    have path := domi b bS hsb.symm htb.symm r (RS r hr) (fun e => bR (e ▸ hr))
    have key : ∀ m, Relation.ReflTransGen (fun p q => q ∈ N p ∧ q ≠ b) s m → m ∈ S ∧ m ≠ b ∧
        (m ∈ R → ∃ p, (p = z3 ∨ p = d) ∧ Go (Shape.A N d R) Set.univ p m) := by
      intro m hm'
      induction hm' with
      | refl => exact ⟨hm.sS, hsb, fun hs => absurd hs sR⟩
      | tail _ hc ih =>
        rename_i m c _
        obtain ⟨hmS, hmb, ih⟩ := ih
        refine ⟨hm.gr.sub m hmS hc.1, hc.2, fun hcR => ?_⟩
        have hcN := hc.1
        rcases inS m hmS with e | e | e | e | e | e
        · rw [e, hm.Ns] at hcN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
          rcases hcN with e | e | e
          · exact absurd (e ▸ hcR) tR
          · exact absurd (e ▸ hcR) aR
          · exact absurd (e ▸ hcR) bR
        · rw [e, hm.Nt] at hcN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
          rcases hcN with e | e | e
          · exact absurd (e ▸ hcR) sR
          · exact absurd (e ▸ hcR) aR
          · exact absurd (e ▸ hcR) dR
        · rw [e, Na] at hcN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
          rcases hcN with e | e | e
          · exact absurd (e ▸ hcR) bR
          · exact absurd (e ▸ hcR) dR
          · exact ⟨z3, Or.inl rfl, by rw [e]; exact Go.refl trivial⟩
        · exact absurd e hmb
        · exact ⟨d, Or.inr rfl, (Go.refl trivial).tail ⟨e ▸ hcN, Or.inr rfl, Or.inl hcR⟩ trivial⟩
        · obtain ⟨p, hp, hg⟩ := ih e
          exact ⟨p, hp, hg.tail ⟨hcN, Or.inl e, Or.inl hcR⟩ trivial⟩
    exact (key r path).2.2 hr

  have Rt : ∀ r ∈ R, t ∉ N r := by
    intro y0 hy0 hty0
    obtain ⟨x1, hx1, x2, hx2, hx12, sx1, sx2⟩ := two
    have : Nonempty V := ⟨s⟩
    let A' : V → V → Prop := fun u v => v ∈ N u ∧ (u ∈ R ∨ u = d) ∧ (v ∈ R ∨ v = d ∨ v = s ∨ v = t)
    have hA : ∀ u v, Shape.A N d R u v → A' u v := fun u v huv => ⟨huv.1, huv.2.1, huv.2.2.imp id Or.inl⟩
    have A'S : ∀ u v, A' u v → u ∈ S ∧ v ∈ S := by
      rintro u v ⟨huv, hu, -⟩
      have huS : u ∈ S := hu.elim (RS u) (fun e => e ▸ dS)
      exact ⟨huS, hm.gr.sub u huS huv⟩
    have gmem : ∀ (X : Set V) (p m : V), (p = z3 ∨ p = d) → Go A' X p m → m ∈ R ∨ m = d ∨ m = s ∨ m = t := by
      intro X p m hp hg
      rcases Relation.ReflTransGen.cases_tail hg.2 with e | ⟨c, -, hc⟩
      · rcases hp with e' | e'
        · exact Or.inl (by rw [e, e']; exact z3R)
        · exact Or.inr (Or.inl (e.trans e'))
      · exact hc.1.2.2
    have mS : ∀ m, (m ∈ R ∨ m = d ∨ m = s ∨ m = t) → m ∈ S ∧ m ≠ a ∧ m ≠ b := by
      rintro m (hmR | e | e | e)
      · have := (Rdef m).1 hmR
        exact ⟨this.1, this.2.2.2.1, this.2.2.2.2.1⟩
      · exact ⟨e ▸ dS, fun e' => had (e'.symm.trans e), fun e' => hbd (e'.symm.trans e)⟩
      · exact ⟨e ▸ hm.sS, fun e' => hsa (e.symm.trans e'), fun e' => hsb (e.symm.trans e')⟩
      · exact ⟨e ▸ hm.tS, fun e' => hta (e.symm.trans e'), fun e' => htb (e.symm.trans e')⟩
    by_cases H : ∀ z : V, ∃ p ∈ ({z3, d} : Set V), ∃ e ∈ ({s, t} : Set V), Go A' {w | w ≠ z} p e
    ·
      have order1 : ∀ X Y : Set V, (∀ v ∈ X, v ∉ Y) → Go A' X z3 s → Go A' Y d t → False := by
        intro X Y hd g g'
        apply hm.no
        refine ⟨{a} ∪ On A' X z3 s, On A' Y d t, Or.inr ⟨g, Go.refl g.mem⟩, ⟨g', Go.refl g'.mem⟩, ?_, ?_, ?_, ?_, ?_⟩
        · rintro v (e | hv)
          · exact (Set.mem_singleton_iff.1 e) ▸ aS
          · exact (mS v (gmem X z3 v (Or.inl rfl) hv.1)).1
        · exact fun v hv => (mS v (gmem Y d v (Or.inr rfl) hv.1)).1
        · rw [Set.disjoint_left]
          rintro v (e | hv) hv'
          · exact (mS v (gmem Y d v (Or.inr rfl) hv'.1)).2.1 e
          · exact hd v (On.sub hv) (On.sub hv')
        · rintro v (e | hv)
          · exact ⟨z3, by rw [Set.mem_singleton_iff.1 e]; exact hz3, Or.inr (On.start g)⟩
          · rcases On.next hv with e | ⟨c, hc, hcO⟩
            · exact ⟨a, by rw [e]; exact as, Or.inl rfl⟩
            · exact ⟨c, hc.1, Or.inr hcO⟩
        · intro v hv
          rcases On.next hv with e | ⟨c, hc, hcO⟩
          · exact ⟨d, by rw [e]; exact dt, On.start g'⟩
          · exact ⟨c, hc.1, hcO⟩
      have order2 : ∀ X Y : Set V, (∀ v ∈ X, v ∉ Y) → Go A' X z3 t → Go A' Y d s → False := by
        intro X Y hd g g'
        apply hm.no
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_21
        refine ⟨{b} ∪ On A' Y d s, {a} ∪ On A' X z3 t, Or.inr ⟨g', Go.refl g'.mem⟩, Or.inr ⟨g, Go.refl g.mem⟩, ?_, ?_, ?_, ?_, ?_⟩
        · rintro v (e | hv)
          · exact (Set.mem_singleton_iff.1 e) ▸ bS
          · exact (mS v (gmem Y d v (Or.inr rfl) hv.1)).1
        · rintro v (e | hv)
          · exact (Set.mem_singleton_iff.1 e) ▸ aS
          · exact (mS v (gmem X z3 v (Or.inl rfl) hv.1)).1
        · rw [Set.disjoint_left]
          rintro v (e | hv) (e' | hv')
          · exact hab (Eq.trans (Eq.symm e') e)
          · exact (mS v (gmem X z3 v (Or.inl rfl) hv'.1)).2.2 e
          · exact (mS v (gmem Y d v (Or.inr rfl) hv.1)).2.1 e'
          · exact hd v (On.sub hv') (On.sub hv)
        · rintro v (e | hv)
          · exact ⟨d, by rw [Set.mem_singleton_iff.1 e]; exact hbNd, Or.inr (On.start g')⟩
          · rcases On.next hv with e | ⟨c, hc, hcO⟩
            · exact ⟨b, by rw [e]; exact bs, Or.inl rfl⟩
            · exact ⟨c, hc.1, Or.inr hcO⟩
        · rintro v (e | hv)
          · exact ⟨z3, by rw [Set.mem_singleton_iff.1 e]; exact hz3, Or.inr (On.start g)⟩
          · rcases On.next hv with e | ⟨c, hc, hcO⟩
            · exact ⟨a, by rw [e]; exact at', Or.inl rfl⟩
            · exact ⟨c, hc.1, Or.inr hcO⟩
      obtain ⟨X, Y, hd, ⟨p, hp, e, he, g⟩, ⟨p', hp', e', he', g'⟩⟩ := menger_rel S A' A'S {z3, d} {s, t} H
      rw [Set.disjoint_left] at hd
      have both : ∀ X Y : Set V, (∀ v ∈ X, v ∉ Y) → ∀ e e', (e = s ∨ e = t) → (e' = s ∨ e' = t) →
          Go A' X z3 e → Go A' Y d e' → False := by
        intro X Y hd e e' he he' g g'
        rcases he with rfl | rfl <;> rcases he' with rfl | rfl
        · exact hd _ g.mem g'.mem
        · exact order1 X Y hd g g'
        · exact order2 X Y hd g g'
        · exact hd _ g.mem g'.mem
      rcases hp with hp | hp <;> rcases hp' with hp' | hp'
      · exact hd (hp ▸ g.1) (hp' ▸ g'.1)
      · exact both X Y (fun v => @hd v) e e' he he' (hp ▸ g) ((Set.mem_singleton_iff.1 hp') ▸ g')
      · exact both Y X (fun v hv hv' => hd hv' hv) e' e he' he (hp' ▸ g') ((Set.mem_singleton_iff.1 hp) ▸ g)
      · exact hd ((Set.mem_singleton_iff.1 hp) ▸ g.1) ((Set.mem_singleton_iff.1 hp') ▸ g'.1)
    push Not at H
    obtain ⟨z, hz⟩ := H
    have src : ∀ p, (p = z3 ∨ p = d) → p ∈ R ∨ p = d := fun p hp => hp.imp (fun e => by rw [e]; exact z3R) id
    have hzRD : z ∈ R ∨ z = d := by
      by_contra hzn
      have ext : ∀ r ∈ R, ∀ e, (e = s ∨ e = t) → e ∈ N r → e ≠ z → False := by
        intro r hr e he her hez
        obtain ⟨p, hp, -, hg⟩ := reach r hr
        refine hz p hp e he (Go.tail (b := r) ⟨fun e' => hzn (e' ▸ src p hp), ?_⟩ ⟨her, Or.inl hr, Or.inr (Or.inr he)⟩ hez)
        exact Relation.ReflTransGen.mono (fun u v huv => ⟨hA u v huv.1, fun e' => hzn (e' ▸ huv.1.2.2)⟩) _ _ hg
      by_cases e : t = z
      · exact ext x1 hx1 s (Or.inl rfl) sx1 (fun e' => hm.st (e'.trans e.symm))
      · exact ext y0 hy0 t (Or.inr rfl) hty0 e
    have zs : z ≠ s := fun e => hzRD.elim (fun hR => sR (e ▸ hR)) (fun e' => hsd (e.symm.trans e'))
    have zt : z ≠ t := fun e => hzRD.elim (fun hR => tR (e ▸ hR)) (fun e' => htd (e.symm.trans e'))
    have zS : z ∈ S := hzRD.elim (RS z) (fun e => e ▸ dS)
    let Pre : Set V := Shape.Pre N d z3 R z
    have preRD : ∀ m ∈ Pre, m ∈ R ∨ m = d := by
      rintro m ⟨p, hp, hg⟩
      rcases Relation.ReflTransGen.cases_tail hg.2 with e | ⟨c, -, hc⟩
      · rw [e]; exact src p hp
      · exact hc.1.2.2
    have preNo : ∀ m ∈ Pre, s ∉ N m ∧ t ∉ N m := by
      rintro m hmP
      have hmr := preRD m hmP
      obtain ⟨p, hp, hg⟩ := hmP
      have hg' := hg.mono hA subset_rfl
      exact ⟨fun hs => hz p hp s (Or.inl rfl) (hg'.tail ⟨hs, hmr, Or.inr (Or.inr (Or.inl rfl))⟩ zs.symm),
        fun ht => hz p hp t (Or.inr rfl) (hg'.tail ⟨ht, hmr, Or.inr (Or.inr (Or.inr rfl))⟩ zt.symm)⟩
    have preStep : ∀ m ∈ Pre, ∀ c ∈ N m, (c ∈ R ∨ c = d) → c ≠ z → c ∈ Pre :=
      fun m hmP c hc hcr hcz => Shape.pre_step hmP hc (preRD m hmP) hcr hcz
    have z3d : z3 ≠ d := z3'.2.2.2.2.2
    have dPre : z ≠ d → d ∈ Pre := fun e => ⟨d, Or.inr rfl, Go.refl e.symm⟩
    have zPre : z ≠ z3 → z3 ∈ Pre := fun e => ⟨z3, Or.inl rfl, Go.refl e.symm⟩
    obtain ⟨x, hxR, sx, hxz⟩ : ∃ x ∈ R, s ∈ N x ∧ x ≠ z := by
      by_cases e : x1 = z
      · exact ⟨x2, hx2, sx2, fun e' => hx12 (e.trans e'.symm)⟩
      · exact ⟨x1, hx1, sx1, e⟩
    let W : Set V := {w | w ∈ R ∧ w ≠ z ∧ w ∉ Pre}
    have path := domi z zS zs zt x (RS x hxR) hxz
    have key : ∀ m, Relation.ReflTransGen (fun p q => q ∈ N p ∧ q ≠ z) s m → m ∈ S ∧ m ≠ z ∧
        (m ∈ R → m ∈ Pre ∨ ∃ q ∈ N b, Go (Shape.A N d R) W q m) := by
      intro m hm'
      induction hm' with
      | refl => exact ⟨hm.sS, zs.symm, fun hs => absurd hs sR⟩
      | tail _ hc ih =>
        rename_i m c _
        obtain ⟨hmS, hmz, ih⟩ := ih
        obtain ⟨hcN, hcz⟩ := hc
        refine ⟨hm.gr.sub m hmS hcN, hcz, fun hcR => ?_⟩
        by_cases hcP : c ∈ Pre
        · exact Or.inl hcP
        have hcW : c ∈ W := ⟨hcR, hcz, hcP⟩
        rcases inS m hmS with e | e | e | e | e | e
        · rw [e, hm.Ns] at hcN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
          rcases hcN with e | e | e
          · exact absurd (e ▸ hcR) tR
          · exact absurd (e ▸ hcR) aR
          · exact absurd (e ▸ hcR) bR
        · rw [e, hm.Nt] at hcN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
          rcases hcN with e | e | e
          · exact absurd (e ▸ hcR) sR
          · exact absurd (e ▸ hcR) aR
          · exact absurd (e ▸ hcR) dR
        · rw [e, Na] at hcN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
          rcases hcN with e | e | e
          · exact absurd (e ▸ hcR) bR
          · exact absurd (e ▸ hcR) dR
          · exact absurd (by rw [e]; exact zPre (fun e' => hcz (e.trans e'.symm))) hcP
        · exact Or.inr ⟨c, e ▸ hcN, Go.refl hcW⟩
        · exact absurd (preStep d (dPre (fun e' => hmz (e.trans e'.symm))) c (e ▸ hcN) (Or.inl hcR) hcz) hcP
        · rcases ih e with hmP | ⟨q, hq, hg⟩
          · exact absurd (preStep m hmP c hcN (Or.inl hcR) hcz) hcP
          · exact Or.inr ⟨q, hq, hg.tail ⟨hcN, Or.inl e, Or.inl hcR⟩ hcW⟩
    obtain ⟨q, hq, hg⟩ := ((key x path).2.2 hxR).resolve_left (fun hP => (preNo x hP).1 sx)
    apply hm.no
    refine ⟨{s, b} ∪ On (Shape.A N d R) W q x, {t, a} ∪ Pre, Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), ?_, ?_, ?_, ?_, ?_⟩
    · rintro v ((e | e) | hv)
      · exact e ▸ hm.sS
      · exact (Set.mem_singleton_iff.1 e) ▸ bS
      · exact RS v (On.sub hv).1
    · rintro v ((e | e) | hv)
      · exact e ▸ hm.tS
      · exact (Set.mem_singleton_iff.1 e) ▸ aS
      · exact (preRD v hv).elim (RS v) (fun e => e ▸ dS)
    · rw [Set.disjoint_left]
      rintro v ((e | e) | hv) ((e' | e') | hv')
      · exact hm.st (Eq.trans (Eq.symm e) e')
      · exact hsa (Eq.trans (Eq.symm e) e')
      · exact (preRD v hv').elim (fun hR => sR (e ▸ hR)) (fun e' => hsd (Eq.trans (Eq.symm e) e'))
      · exact htb (Eq.trans (Eq.symm e') e)
      · exact hab (Eq.trans (Eq.symm e') e)
      · exact (preRD v hv').elim (fun hR => bR (e ▸ hR)) (fun e' => hbd (Eq.trans (Eq.symm e) e'))
      · exact tR (e' ▸ (On.sub hv).1)
      · exact aR (e' ▸ (On.sub hv).1)
      · exact (On.sub hv).2.2 hv'
    · rintro v ((e | e) | hv)
      · exact ⟨b, by rw [e]; exact bs, Or.inl (Or.inr rfl)⟩
      · exact ⟨q, by rw [Set.mem_singleton_iff.1 e]; exact hq, Or.inr (On.start hg)⟩
      · rcases On.next hv with e | ⟨c, hc, hcO⟩
        · exact ⟨s, by rw [e]; exact sx, Or.inl (Or.inl rfl)⟩
        · exact ⟨c, hc.1, Or.inr hcO⟩
    · rintro v ((e | e) | hv)
      · exact ⟨a, by rw [e]; exact at', Or.inl (Or.inr rfl)⟩
      · have ev := Set.mem_singleton_iff.1 e
        by_cases e' : z = z3
        · exact ⟨d, by rw [ev]; exact h.ad, Or.inr (dPre (fun e'' => z3d (e'.symm.trans e'')))⟩
        · exact ⟨z3, by rw [ev]; exact hz3, Or.inr (zPre e')⟩
      · rcases preRD v hv with hvR | e
        · obtain ⟨hs, ht⟩ := preNo v hv
          have hvS := RS v hvR
          by_contra hcon
          have cls : ∀ w ∈ N v, w ≠ z → w = a ∨ w = b ∨ w = d := by
            intro w hw hwz
            rcases inS w (hm.gr.sub v hvS hw) with e | e | e | e | e | e
            · exact absurd (e ▸ hw) hs
            · exact absurd (e ▸ hw) ht
            · exact Or.inl e
            · exact Or.inr (Or.inl e)
            · exact Or.inr (Or.inr e)
            · exact absurd ⟨w, hw, Or.inr (preStep v hv w hw (Or.inl e) hwz)⟩ hcon
          obtain ⟨w1, hw1, hw1z, -⟩ := third (hm.deg3 v hvS) z z
          obtain ⟨w2, hw2, hw2z, hw21⟩ := third (hm.deg3 v hvS) z w1
          exact hw21 (thick v hvR w2 hw2 w1 hw1 (cls w2 hw2 hw2z) (cls w1 hw1 hw1z))
        · obtain ⟨w, hw, hwz, -⟩ := third (hm.deg3 d dS) z z
          exact ⟨w, by rw [e]; exact hw, Or.inr (preStep v hv w (by rw [e]; exact hw) (Or.inl (Nd w hw)) hwz)⟩

  have tb : t ∈ N b := by
    obtain ⟨w, hwS, hwt, hwd, htw, hdw⟩ := cov t d hm.tS dt (fun e => hm.st e.1.symm) (fun e => hsd e.2.symm)
    rcases inS w hwS with e | e | e | e | e | e
    · rw [e, hm.Ns] at hdw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdw
      rcases hdw with e | e | e
      · exact absurd e htd.symm
      · exact absurd e had.symm
      · exact absurd e hbd.symm
    · exact absurd e hwt
    · exact absurd (e ▸ htw) tNa
    · exact e ▸ htw
    · exact absurd e hwd
    · exact absurd htw (Rt w e)
  obtain ⟨b3, hb3, hb3d, hb3t⟩ := third (hm.deg3 b bS) d t
  have b3R : b3 ∈ R := ((bout b3 hb3).resolve_left hb3d).resolve_left hb3t
  have Nb : N b = {d, t, b3} := eq_three (hm.deg3 b bS) hbNd tb hb3 htd.symm hb3d.symm hb3t.symm
  exact Shape.impossible (a3 := z3) (b3 := b3) (R := R)
    { gr := hm.gr, ih := hm.ih, no := hm.no, sS := hm.sS, tS := hm.tS, st := hm.st, sd := hsd, tb := htb, bd := hbd,
      Ns := hm.Ns, Nt := hm.Nt, Na := Na, Nb := Nb, Nd := Nd, Rdef := Rdef, a3R := z3R, b3R := b3R, Rt := Rt,
      Rab := fun r hr ha hb => hab (thick r hr a ha b hb (Or.inl rfl) (Or.inr (Or.inl rfl)))
      Rad := fun r hr ha hd => had (thick r hr a ha d hd (Or.inl rfl) (Or.inr (Or.inr rfl)))
      Rbd := fun r hr hb hd => hbd (thick r hr b hb d hd (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
      two := two, reach := reach }

private theorem wm__gh_jkivilin_36545d7c_21 : True := trivial

theorem E1.impossible (h : E1 S N s t a b d) : False := by
  rcases h.arc with e | e
  · exact h.impossible_bd e
  · exact h.symm.impossible_bd e

end
end TwoWalkers

namespace TwoWalkers

variable {V : Type*} [DecidableEq V]

section
variable {S : Finset V} {N : V → Finset V} {s t a b d : V}

theorem OrdArc.symm {x y : V} (h : OrdArc S N t s a d a b x y) : OrdArc S N s t a b a d x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [Zs_comm] at h1 h2
  exact ⟨h1, h2, h3, h5, h4⟩

theorem IsB.symm {B : Set V} (hB : IsB S N s t a b a d B) : IsB S N t s a d a b B := by
  obtain ⟨⟨h1, h2⟩, ⟨x, y, hx, hy, ho⟩, ⟨ha, hb, -, hd⟩, hgen⟩ := hB
  refine ⟨⟨by rw [Zs_comm]; exact h1, by rw [Zs_comm]; exact h2⟩, ⟨x, y, hx, hy, OrdArc.symm ho⟩, ⟨ha, hd, ha, hb⟩, ?_⟩
  intro x y hx hy ho
  rw [Zs_comm]
  exact hgen x y hx hy (OrdArc.symm ho)

theorem caseE_w (h : Min S N s t a b a d) (hbd : b ≠ d) {B : Set V} (hB : IsB S N s t a b a d B) {w : V} (hw : w ∈ B)
    (hE : ∀ x y, x ∈ B → y ∈ B → OrdArc S N s t a b a d x y → x = w ∨ y = w) (hwa : w ≠ a) (hwb : w ≠ b) (hwd : w ≠ d) : False := by
  obtain ⟨⟨aS, bS, dS⟩, ⟨hsa, hsb, hsd, hta, htb, htd, hab, had⟩, sNa, sNb, tNa, tNd⟩ := h.one hbd
  obtain ⟨haB, hbB, -, hdB⟩ := hB.special
  have hBZ := hB.closed2.1
  have hwS : w ∈ S := (h.Zmem.1 (hBZ hw)).2.2
  have loopB : ∀ v ∈ B, v ∉ N v := fun v hv => h.gr.loop v (h.Zmem.1 (hBZ hv)).2.2
  have as : a ∈ N s := by simp [h.Ns]
  have bs : b ∈ N s := by simp [h.Ns]
  have at' : a ∈ N t := by simp [h.Nt]
  have dt : d ∈ N t := by simp [h.Nt]
  have out : ∀ v ∈ B, v ≠ w → ∀ z ∈ N v, z ∈ B → z = w ∨ (v = a ∧ z = b) ∨ (v = a ∧ z = d) ∨ (v = b ∧ z = a) ∨ (v = d ∧ z = a) := by
    intro v hv hvw z hz hzB
    by_cases ho : OrdArc S N s t a b a d v z
    · exact Or.inl ((hE v z hv hzB ho).resolve_left hvw)
    · have hzv : z ≠ v := fun e => loopB v hv (e ▸ hz)
      have : ((v = a ∨ v = b) ∧ (z = a ∨ z = b)) ∨ ((v = a ∨ v = d) ∧ (z = a ∨ z = d)) := by
        by_contra hcon
        rw [not_or] at hcon
        exact ho ⟨hBZ hv, hBZ hzB, hz, hcon.1, hcon.2⟩
      rcases this with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩
      · exact absurd (h2.trans h1.symm) hzv
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      · exact absurd (h2.trans h1.symm) hzv
      · exact absurd (h2.trans h1.symm) hzv
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
      · exact absurd (h2.trans h1.symm) hzv

-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_22
  have cls : ∀ v ∈ B, v ≠ w → (∃ y1 ∈ N v, ∃ y2 ∈ N v, y1 ≠ y2 ∧ y1 ∈ B ∧ y2 ∈ B) →
      (v = a ∧ ((b ∈ N a ∧ d ∈ N a) ∨ (b ∈ N a ∧ w ∈ N a) ∨ (d ∈ N a ∧ w ∈ N a))) ∨
      (v = b ∧ a ∈ N b ∧ w ∈ N b) ∨ (v = d ∧ a ∈ N d ∧ w ∈ N d) := by
    rintro v hv hvw ⟨y1, h1, y2, h2, h12, b1, b2⟩
    have pick : ∀ p q : V, (∀ z ∈ N v, z ∈ B → z = p ∨ z = q) → p ∈ N v ∧ q ∈ N v := by
      intro p q hpq
      rcases hpq y1 h1 b1 with e1 | e1 <;> rcases hpq y2 h2 b2 with e2 | e2
      · exact absurd (e1.trans e2.symm) h12
      · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
      · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
      · exact absurd (e1.trans e2.symm) h12
    by_cases ea : v = a
    · left
      refine ⟨ea, ?_⟩
      have opt : ∀ z ∈ N v, z ∈ B → z = w ∨ z = b ∨ z = d := by
        intro z hz hzB
        rcases out v hv hvw z hz hzB with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
        · exact absurd (ea.symm.trans e) hab
        · exact absurd (ea.symm.trans e) had
      rw [ea] at h1 h2
      rcases opt y1 (by rw [ea]; exact h1) b1 with e1 | e1 | e1 <;> rcases opt y2 (by rw [ea]; exact h2) b2 with e2 | e2 | e2 <;>
        rw [e1] at h1 <;> rw [e2] at h2
      · exact absurd (e1.trans e2.symm) h12
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact absurd (e1.trans e2.symm) h12
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact absurd (e1.trans e2.symm) h12
    by_cases eb : v = b
    · right; left
      refine ⟨eb, eb ▸ pick a w ?_⟩
      intro z hz hzB
      rcases out v hv hvw z hz hzB with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inr e
      · exact absurd e ea
      · exact absurd e ea
      · exact Or.inl e
      · exact Or.inl e
    by_cases ed : v = d
    · right; right
      refine ⟨ed, ed ▸ pick a w ?_⟩
      intro z hz hzB
      rcases out v hv hvw z hz hzB with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inr e
      · exact absurd e ea
      · exact absurd e ea
      · exact Or.inl e
      · exact Or.inl e
    · have onlyw : ∀ z ∈ N v, z ∈ B → z = w := by
        intro z hz hzB
        rcases out v hv hvw z hz hzB with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact e
        · exact absurd e ea
        · exact absurd e ea
        · exact absurd e eb
        · exact absurd e ed
      exact absurd ((onlyw y1 h1 b1).trans (onlyw y2 h2 b2).symm) h12
  obtain ⟨x0, y0, hx0, hy0, ho0⟩ := hB.arc
  have hxy0 : y0 ≠ x0 := fun e => loopB x0 hx0 (e ▸ ho0.2.2.1)
  obtain ⟨u, huB, huw, hend⟩ : ∃ u ∈ B, u ≠ w ∧ ∀ v, v ≠ w → v ≠ u → v ≠ x0 ∧ v ≠ y0 := by
    rcases hE x0 y0 hx0 hy0 ho0 with e | e
    · exact ⟨y0, hy0, fun e' => hxy0 (e'.trans e.symm), fun v hv hv' => ⟨fun e' => hv (e'.trans e), hv'⟩⟩
    · exact ⟨x0, hx0, fun e' => hxy0 (e.trans e'.symm), fun v hv hv' => ⟨hv', fun e' => hv (e'.trans e)⟩⟩
  have two0 : ∀ v ∈ B, v ≠ w → v ≠ u → ∃ y1 ∈ N v, ∃ y2 ∈ N v, y1 ≠ y2 ∧ y1 ∈ B ∧ y2 ∈ B := by
    intro v hv hvw hvu
    obtain ⟨h1, h2⟩ := hend v hvw hvu
    exact hB.two hx0 hy0 ho0 hv h1 h2
  have ordw : ∀ q, q ∈ B → q ≠ w → w ∈ N q → OrdArc S N s t a b a d q w := by
    intro q hq hqw hwq
    refine ⟨hBZ hq, hBZ hw, hwq, ?_, ?_⟩
    · rintro ⟨-, e | e⟩
      · exact hwa e
      · exact hwb e
    · rintro ⟨-, e | e⟩
      · exact hwa e
      · exact hwd e

  have hq : ∃ q ∈ B, q ≠ w ∧ q ≠ u ∧ w ∈ N q := by
    by_cases e : u = b
    · have hdu : d ≠ u := fun e' => hbd (e.symm.trans e'.symm)
      rcases cls d hdB hwd.symm (two0 d hdB hwd.symm hdu) with ⟨e', -⟩ | ⟨e', -⟩ | ⟨-, -, hwN⟩
      · exact absurd e'.symm had
      · exact absurd e'.symm hbd
      · exact ⟨d, hdB, hwd.symm, hdu, hwN⟩
    · rcases cls b hbB hwb.symm (two0 b hbB hwb.symm (Ne.symm e)) with ⟨e', -⟩ | ⟨-, -, hwN⟩ | ⟨e', -⟩
      · exact absurd e'.symm hab
      · exact ⟨b, hbB, hwb.symm, Ne.symm e, hwN⟩
      · exact absurd e' hbd
  obtain ⟨q, hqB, hqw, hqu, hwq⟩ := hq
  have two : ∀ v ∈ B, v ≠ w → ∃ y1 ∈ N v, ∃ y2 ∈ N v, y1 ≠ y2 ∧ y1 ∈ B ∧ y2 ∈ B := by
    intro v hv hvw
    by_cases e : v = u
    · exact hB.two hqB hw (ordw q hqB hqw hwq) hv (fun e' => hqu (e'.symm.trans e)) hvw
    · exact two0 v hv hvw e
  have hBin : ∀ v ∈ B, v = a ∨ v = b ∨ v = d ∨ v = w := by
    intro v hv
    by_cases e : v = w
    · exact Or.inr (Or.inr (Or.inr e))
    · rcases cls v hv e (two v hv e) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
  obtain ⟨ab', wb⟩ : a ∈ N b ∧ w ∈ N b := by
    rcases cls b hbB hwb.symm (two b hbB hwb.symm) with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd e.symm hab
    · exact e
    · exact absurd e hbd
  obtain ⟨ad', wd⟩ : a ∈ N d ∧ w ∈ N d := by
    rcases cls d hdB hwd.symm (two d hdB hwd.symm) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd e.symm had
    · exact absurd e.symm hbd
    · exact e
  have ha2 : (b ∈ N a ∧ d ∈ N a) ∨ (b ∈ N a ∧ w ∈ N a) ∨ (d ∈ N a ∧ w ∈ N a) := by
    rcases cls a haB hwa.symm (two a haB hwa.symm) with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact absurd e hab
    · exact absurd e had

  have wout : ∀ z ∈ N w, z = s ∨ z = t ∨ z = a ∨ z = b ∨ z = d ∨ (z ∈ Zs S s t ∧ z ∉ B) := by
    intro z hz
    by_cases e1 : z = s
    · exact Or.inl e1
    by_cases e2 : z = t
    · exact Or.inr (Or.inl e2)
    have hzZ : z ∈ Zs S s t := h.Zmem.2 ⟨e2, e1, h.gr.sub w hwS hz⟩
    by_cases hzB : z ∈ B
    · rcases hBin z hzB with e | e | e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
      · exact absurd (e ▸ hz) (h.gr.loop w hwS)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hzZ, hzB⟩))))
  have sub2 : ∀ p r : V, p ∈ B → r ∈ B → ({p, r} : Set V) ⊆ B := by
    rintro p r hp hr v (e | e)
    · exact e ▸ hp
    · exact (Set.mem_singleton_iff.1 e) ▸ hr
  have dis : ∀ p r p' r' : V, p ≠ p' → p ≠ r' → r ≠ p' → r ≠ r' → ∀ v ∈ ({p, r} : Set V), v ∉ ({p', r'} : Set V) := by
    rintro p r p' r' h1 h2 h3 h4 v (e | e) (e' | e')
    · exact h1 (Eq.trans (Eq.symm e) e')
    · exact h2 (Eq.trans (Eq.symm e) e')
    · exact h3 (Eq.trans (Eq.symm e) e')
    · exact h4 (Eq.trans (Eq.symm e) e')

  have aR : ∀ p, (∀ z ∈ N a, z ∈ B → z = p ∨ z = w) → ∃ z ∈ N a, z ∈ Zs S s t ∧ z ∉ B := by
    intro p hp
    obtain ⟨z, hz, hzp, hzw⟩ := third (h.deg3 a aS) p w
    exact ⟨z, hz, h.Zmem.2 ⟨fun e => tNa (e ▸ hz), fun e => sNa (e ▸ hz), h.gr.sub a aS hz⟩,
      fun hzB => (hp z hz hzB).elim hzp hzw⟩

  have Sb : (∃ z ∈ N w, z = s ∨ z = b ∨ (z ∈ Zs S s t ∧ z ∉ B)) → d ∈ N a → False := by
    rintro ⟨z, hz, hz'⟩ hda
    refine h.coreSplit B hBZ hB.thick {b, w} {a, d} (sub2 b w hbB hw) (sub2 a d haB hdB)
      (dis b w a d hab.symm hbd hwa hwd) ⟨b, bs, Or.inl rfl⟩ ⟨a, at', Or.inl rfl⟩ ?_ ?_
    · rintro v (e | e)
      · exact ⟨w, by rw [e]; exact wb, Or.inl (Or.inr rfl)⟩
      · refine ⟨z, by rw [Set.mem_singleton_iff.1 e]; exact hz, ?_⟩
        rcases hz' with e' | e' | e'
        · exact Or.inr (Or.inr e')
        · exact Or.inl (Or.inl e')
        · exact Or.inr (Or.inl e')
    · rintro v (e | e)
      · exact ⟨d, by rw [e]; exact hda, Or.inl (Or.inr rfl)⟩
      · exact ⟨a, by rw [Set.mem_singleton_iff.1 e]; exact ad', Or.inl (Or.inl rfl)⟩
  have Td : (∃ z ∈ N w, z = t ∨ z = d ∨ (z ∈ Zs S s t ∧ z ∉ B)) → b ∈ N a → False := by
    rintro ⟨z, hz, hz'⟩ hba
    refine h.coreSplit' B hBZ hB.thick {a, b} {d, w} (sub2 a b haB hbB) (sub2 d w hdB hw)
      (dis a b d w had hwa.symm hbd hwb.symm) ⟨a, as, Or.inl rfl⟩ ⟨d, dt, Or.inl rfl⟩ ?_ ?_
    · rintro v (e | e)
      · exact ⟨b, by rw [e]; exact hba, Or.inl (Or.inr rfl)⟩
      · exact ⟨a, by rw [Set.mem_singleton_iff.1 e]; exact ab', Or.inl (Or.inl rfl)⟩
    · rintro v (e | e)
      · exact ⟨w, by rw [e]; exact wd, Or.inl (Or.inr rfl)⟩
      · refine ⟨z, by rw [Set.mem_singleton_iff.1 e]; exact hz, ?_⟩
        rcases hz' with e' | e' | e'
        · exact Or.inr (Or.inr e')
        · exact Or.inl (Or.inl e')
        · exact Or.inr (Or.inl e')
  by_cases hba : b ∈ N a
  · by_cases hT : ∃ z ∈ N w, z = t ∨ z = d ∨ (z ∈ Zs S s t ∧ z ∉ B)
    · exact Td hT hba
    push Not at hT
    have w3 : a ∈ N w ∧ b ∈ N w ∧ s ∈ N w := by
      apply all_three (h.deg3 w hwS)
      intro z hz
      obtain ⟨h1, h2, h3⟩ := hT z hz
      rcases wout z hz with e | e | e | e | e | e
      · exact Or.inr (Or.inr e)
      · exact absurd e h1
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact absurd e h2
      · exact absurd (h3 e.1) e.2
    by_cases hda : d ∈ N a
    · exact Sb ⟨s, w3.2.2, Or.inl rfl⟩ hda
    · obtain ⟨z, hz, hzR⟩ := aR b (by
        intro z hz hzB
        rcases hBin z hzB with e | e | e | e
        · exact absurd (e ▸ hz) (h.gr.loop a aS)
        · exact Or.inl e
        · exact absurd (e ▸ hz) hda
        · exact Or.inr e)
      refine h.coreSplit' B hBZ hB.thick {b, w} {a, a} (sub2 b w hbB hw) (sub2 a a haB haB)
        (dis b w a a hab.symm hab.symm hwa hwa) ⟨b, bs, Or.inl rfl⟩ ⟨a, at', Or.inl rfl⟩ ?_ ?_
      · rintro v (e | e)
        · exact ⟨w, by rw [e]; exact wb, Or.inl (Or.inr rfl)⟩
        · exact ⟨s, by rw [Set.mem_singleton_iff.1 e]; exact w3.2.2, Or.inr rfl⟩
      · rintro v (e | e)
        · exact ⟨z, by rw [e]; exact hz, Or.inr (Or.inl hzR)⟩
        · exact ⟨z, by rw [Set.mem_singleton_iff.1 e]; exact hz, Or.inr (Or.inl hzR)⟩
  · have hda : d ∈ N a := by
      rcases ha2 with e | e | e
      · exact e.2
      · exact absurd e.1 hba
      · exact e.1
    by_cases hT : ∃ z ∈ N w, z = s ∨ z = b ∨ (z ∈ Zs S s t ∧ z ∉ B)
    · exact Sb hT hda
    push Not at hT
    have w3 : a ∈ N w ∧ d ∈ N w ∧ t ∈ N w := by
      apply all_three (h.deg3 w hwS)
      intro z hz
      obtain ⟨h1, h2, h3⟩ := hT z hz
      rcases wout z hz with e | e | e | e | e | e
      · exact absurd e h1
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
      · exact absurd e h2
      · exact Or.inr (Or.inl e)
      · exact absurd (h3 e.1) e.2
    obtain ⟨z, hz, hzR⟩ := aR d (by
      intro z hz hzB
      rcases hBin z hzB with e | e | e | e
      · exact absurd (e ▸ hz) (h.gr.loop a aS)
      · exact absurd (e ▸ hz) hba
      · exact Or.inl e
      · exact Or.inr e)
    refine h.coreSplit B hBZ hB.thick {a, a} {d, w} (sub2 a a haB haB) (sub2 d w hdB hw)
      (dis a a d w had hwa.symm had hwa.symm) ⟨a, as, Or.inl rfl⟩ ⟨d, dt, Or.inl rfl⟩ ?_ ?_
    · rintro v (e | e)
      · exact ⟨z, by rw [e]; exact hz, Or.inr (Or.inl hzR)⟩
      · exact ⟨z, by rw [Set.mem_singleton_iff.1 e]; exact hz, Or.inr (Or.inl hzR)⟩
    · rintro v (e | e)
      · exact ⟨w, by rw [e]; exact wd, Or.inl (Or.inr rfl)⟩
      · exact ⟨t, by rw [Set.mem_singleton_iff.1 e]; exact w3.2.2, Or.inr rfl⟩

-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_23
private theorem wm__gh_jkivilin_36545d7c_23 : True := trivial

theorem caseE_one_shared (h : Min S N s t a b a d) (hbd : b ≠ d) {B : Set V} (hB : IsB S N s t a b a d B)
    (hE : CaseE S N s t a b a d B) : False := by
  obtain ⟨⟨aS, bS, dS⟩, ⟨hsa, hsb, hsd, hta, htb, htd, hab, had⟩, -⟩ := h.one hbd
  obtain ⟨w, hw, hE⟩ := hE
  by_cases hwb : w = b
  · subst hwb
    exact (caseE_b h hbd hB hE).impossible
  by_cases hwd : w = d
  · subst hwd
    refine (caseE_b h.symm hbd.symm hB.symm ?_).impossible
    exact fun x y hx hy ho => hE x y hx hy (OrdArc.symm ho)
  by_cases hwa : w = a
  ·
    subst hwa
    obtain ⟨haB, hbB, -, hdB⟩ := hB.special
    obtain ⟨x0, y0, hx0, hy0, ho0⟩ := hB.arc
    have hbx : b ≠ x0 := by
      intro e
      rcases hE x0 y0 hx0 hy0 ho0 with e' | e'
      · exact hab (e'.symm.trans e.symm)
      · exact ho0.2.2.2.1 ⟨Or.inr e.symm, Or.inl e'⟩
    have hby : b ≠ y0 := by
      intro e
      rcases hE x0 y0 hx0 hy0 ho0 with e' | e'
      · exact ho0.2.2.2.1 ⟨Or.inl e', Or.inr e.symm⟩
      · exact hab (e'.symm.trans e.symm)
    obtain ⟨y1, h1, y2, h2, h12, b1, b2⟩ := hB.two hx0 hy0 ho0 hbB hbx hby
    have only : ∀ z ∈ N b, z ∈ B → z = w := by
      intro z hz hzB
      by_contra hzw
      have hzb : z ≠ b := fun e => h.gr.loop b bS (e ▸ hz)
      have : OrdArc S N s t w b w d b z := by
        refine ⟨hB.closed2.1 hbB, hB.closed2.1 hzB, hz, ?_, ?_⟩
        · rintro ⟨-, e | e⟩
          · exact hzw e
          · exact hzb e
        · rintro ⟨e | e, -⟩
          · exact hab e.symm
          · exact hbd e
      rcases hE b z hbB hzB this with e | e
      · exact hab e.symm
      · exact hzw e
    exact h12 ((only y1 h1 b1).trans (only y2 h2 b2).symm)
  · exact caseE_w h hbd hB hw hE hwa hwb hwd

end
end TwoWalkers

namespace TwoWalkers

section
variable {V : Type*} [DecidableEq V]

def HN0 (V : Type*) [DecidableEq V] : Prop := ∀ (S : Finset V) (N : V → Finset V) (s t a b c d : V), Min S N s t a b c d →
  a ≠ c → a ≠ d → b ≠ c → b ≠ d → CaseN S N s t a b c d → False
def HN1 (V : Type*) [DecidableEq V] : Prop := ∀ (S : Finset V) (N : V → Finset V) (s t a b d : V), Min S N s t a b a d →
  b ≠ d → CaseN S N s t a b a d → False

variable {S : Finset V} {N : V → Finset V} {s t a b c d : V}

theorem one_shared (H1 : HN1 V) (h : Min S N s t a b a d) (hbd : b ≠ d) : False := by
  obtain ⟨-, ⟨hsa, hsb, hsd, hta, htb, htd, hab, had⟩, -⟩ := h.one hbd
  obtain ⟨B, hB, hN | hE⟩ := structure_theorem h (fun e => hbd e.2) (fun e => had e.1)
  · exact H1 S N s t a b d h hbd hN
  · exact caseE_one_shared h hbd hB hE

theorem none_shared (H0 : HN0 V) (h : Min S N s t a b c d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : False := by
  obtain ⟨B, hB, hN | hE⟩ := structure_theorem h (fun e => hac e.1) (fun e => had e.1)
  · exact H0 S N s t a b c d h hac had hbc hbd hN
  · exact caseE_none_shared h hac had hbc hbd hB hE

theorem no_min (H0 : HN0 V) (H1 : HN1 V) (h : Min S N s t a b c d) : False := by
  have swap1 : Min S N s t b a c d := { h with Ns := by rw [h.Ns, Finset.pair_comm] }
  have swap2 : Min S N s t a b d c := { h with Nt := by rw [h.Nt, Finset.pair_comm] }
  have swap12 : Min S N s t b a d c := { swap1 with Nt := by rw [h.Nt, Finset.pair_comm] }
  have hab : a ≠ b := by
    rintro rfl
    have := h.deg3 s h.sS
    rw [h.Ns, Finset.pair_eq_singleton] at this
    have := Finset.card_le_two (a := t) (b := a)
    omega
  have both : ∀ {p q : V}, p ≠ q → N s = {t, p, q} → N t = {s, p, q} → False := fun hpq h1 h2 =>
    h.no (both_shared S N h.gr h.ih s t _ _ h.sS h.tS h.st hpq h1 h2)
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd; exact both hab h.Ns h.Nt
    · exact one_shared H1 h hbd
  by_cases had : a = d
  · subst had
    by_cases hbc : b = c
    · subst hbc; exact both hab h.Ns (by rw [h.Nt, Finset.pair_comm])
    · exact one_shared H1 swap2 hbc
  by_cases hbc : b = c
  · subst hbc
    exact one_shared H1 swap1 had
  by_cases hbd : b = d
  · subst hbd
    exact one_shared H1 swap12 hac
  · exact none_shared H0 h hac had hbc hbd

theorem all_split (H0 : HN0 V) (H1 : HN1 V) (n : ℕ) : ∀ (S : Finset V) (N : V → Finset V), S.card = n → Gr S N →
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Split S N u v := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro S N hn hG s hs t ht hst
    by_contra hno
    have ih : ∀ (S' : Finset V) (N' : V → Finset V), S'.card < S.card → Gr S' N' →
        ∀ u ∈ S', ∀ v ∈ S', u ≠ v → Split S' N' u v := fun S' N' hlt hG' => IH S'.card (hn ▸ hlt) S' N' rfl hG'

    have pair : ∀ p ∈ S, ∀ q, ∃ x y, x ≠ y ∧ x ∈ N p ∧ y ∈ N p ∧ x ≠ q ∧ y ≠ q := by
      intro p hp q
      have h2 : 1 < ((N p).erase q).card := by
        have := Finset.pred_card_le_card_erase (s := N p) (a := q)
        have := hG.deg p hp
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2
      exact ⟨x, y, hxy, Finset.mem_of_mem_erase hx, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hx, Finset.ne_of_mem_erase hy⟩
    obtain ⟨a, b, hab, haN, hbN, hat, hbt⟩ := pair s hs t
    obtain ⟨c, d, hcd, hcN, hdN, hcs, hds⟩ := pair t ht s
    have sub3 : ∀ v, ∃ X : Finset V, v ∈ S → X ⊆ N v ∧ X.card = 3 := by
      intro v
      by_cases hv : v ∈ S
      · obtain ⟨X, hX, hc⟩ := Finset.exists_subset_card_eq (hG.deg v hv)
        exact ⟨X, fun _ => ⟨hX, hc⟩⟩
      · exact ⟨∅, fun h => absurd h hv⟩
    choose X hX using sub3
    let M : V → Finset V := fun v => if v = s then {t, a, b} else if v = t then {s, c, d} else X v
    have Ms : M s = {t, a, b} := by simp [M]
    have Mt : M t = {s, c, d} := by simp [M, hst.symm]
    have Mo : ∀ v, v ≠ s → v ≠ t → M v = X v := by
      intro v h1 h2
      simp [M, h1, h2]
    have card3 : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset V).card = 3 := by
      intro x y z h1 h2 h3
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_insert_of_notMem (by simpa using h3), Finset.card_singleton]
    have deg3 : ∀ v ∈ S, (M v).card = 3 := by
      intro v hv
      by_cases h1 : v = s
      · rw [h1, Ms]; exact card3 t a b hat.symm hbt.symm hab
      by_cases h2 : v = t
      · rw [h2, Mt]; exact card3 s c d hcs.symm hds.symm hcd
      · rw [Mo v h1 h2]; exact (hX v hv).2
    have Msub : ∀ v ∈ S, ∀ w ∈ M v, w ∈ N v ∨ (v = s ∧ w = t) ∨ (v = t ∧ w = s) := by
      intro v hv w hw
      by_cases h1 : v = s
      · rw [h1, Ms] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with e | e | e
        · exact Or.inr (Or.inl ⟨h1, e⟩)
        · exact Or.inl (by rw [h1, e]; exact haN)
        · exact Or.inl (by rw [h1, e]; exact hbN)
      by_cases h2 : v = t
      · rw [h2, Mt] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with e | e | e
        · exact Or.inr (Or.inr ⟨h2, e⟩)
        · exact Or.inl (by rw [h2, e]; exact hcN)
        · exact Or.inl (by rw [h2, e]; exact hdN)
      · rw [Mo v h1 h2] at hw
        exact Or.inl ((hX v hv).1 hw)
    have hGM : Gr S M := by
      refine ⟨?_, ?_, fun v hv => (deg3 v hv).ge⟩
      · intro v hv w hw
        rcases Msub v hv w hw with h | ⟨-, e⟩ | ⟨-, e⟩
        · exact hG.sub v hv h
        · exact e ▸ ht
        · exact e ▸ hs
      · intro v hv hw
        rcases Msub v hv v hw with h | ⟨e, e'⟩ | ⟨e, e'⟩
        · exact hG.loop v hv h
        · exact hst (e.symm.trans e')
        · exact hst (e'.symm.trans e)
    have hnoM : ¬ Split S M s t := by
      rintro ⟨A, B, hsA, htB, hA, hB, hd, cA, cB⟩
      rw [Set.disjoint_left] at hd
      refine hno ⟨A, B, hsA, htB, hA, hB, Set.disjoint_left.2 hd, ?_, ?_⟩
      · intro v hv
        obtain ⟨w, hw, hwA⟩ := cA v hv
        rcases Msub v (hA hv) w hw with h | ⟨-, e⟩ | ⟨e, -⟩
        · exact ⟨w, h, hwA⟩
        · exact absurd htB (hd (e ▸ hwA))
        · exact absurd htB (hd (e ▸ hv))
      · intro v hv
        obtain ⟨w, hw, hwB⟩ := cB v hv
        rcases Msub v (hB hv) w hw with h | ⟨e, -⟩ | ⟨-, e⟩
        · exact ⟨w, h, hwB⟩
        · exact absurd (e ▸ hv) (hd hsA)
        · exact absurd (e ▸ hwB) (hd hsA)
    exact no_min H0 H1 (S := S) (N := M) (s := s) (t := t) (a := a) (b := b) (c := c) (d := d)
      { gr := hGM, ih := ih, no := hnoM, sS := hs, tS := ht, st := hst, deg3 := deg3, Ns := Ms, Nt := Mt }

end

theorem exists_walk {V : Type*} {N : V → Finset V} {A : Set V} (hA : ∀ v ∈ A, ∃ w ∈ N v, w ∈ A) {s : V} (hs : s ∈ A) :
    ∃ p : ℕ → V, p 0 = s ∧ (∀ i, p i ∈ A) ∧ ∀ i, p (i + 1) ∈ N (p i) := by
  classical
  choose f hf hfA using hA
  let g : ℕ → A := fun i => Nat.rec ⟨s, hs⟩ (fun _ v => ⟨f v.1 v.2, hfA v.1 v.2⟩) i
  exact ⟨fun i => (g i).1, rfl, fun i => (g i).2, fun i => hf (g i).1 (g i).2⟩

theorem row (H0 : HN0 ℕ) (H1 : HN1 ℕ) : ∀ (N : List (List ℕ)) (u v : ℕ),
    (∀ w : ℕ, w < N.length → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length)) →
    u < N.length → v < N.length → u ≠ v →
    (∀ w : ℕ, w < N.length → ∃ x y z : ℕ, x ∈ N.getD w [] ∧ y ∈ N.getD w [] ∧ z ∈ N.getD w [] ∧
       x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) →
    ∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = v ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro N u v hN hu hv huv hdeg
  let M : ℕ → Finset ℕ := fun w => (N.getD w []).toFinset.erase w
  have hM : ∀ w x, x ∈ M w → x ∈ N.getD w [] := fun w x hx => List.mem_toFinset.1 (Finset.mem_of_mem_erase hx)
  have hG : Gr (Finset.range N.length) M := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw x hx
      exact Finset.mem_range.2 ((hN w (Finset.mem_range.1 hw)).2 x (hM w x hx))
    · intro w _ hw
      exact (Finset.mem_erase.1 hw).1 rfl
    · intro w hw
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hxw, hyw, hzw⟩ := hdeg w (Finset.mem_range.1 hw)
      have hsub : ({x, y, z} : Finset ℕ) ⊆ M w := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact Finset.mem_erase.2 ⟨hxw, List.mem_toFinset.2 hx⟩
        · exact Finset.mem_erase.2 ⟨hyw, List.mem_toFinset.2 hy⟩
        · exact Finset.mem_erase.2 ⟨hzw, List.mem_toFinset.2 hz⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_insert_of_notMem (by simpa using hyz),
        Finset.card_singleton] at this
  obtain ⟨A, B, huA, hvB, -, -, hd, cA, cB⟩ := all_split H0 H1 _ (Finset.range N.length) M rfl hG u (Finset.mem_range.2 hu) v
    (Finset.mem_range.2 hv) huv
  obtain ⟨p, hp0, hpA, hp⟩ := exists_walk cA huA
  obtain ⟨q, hq0, hqB, hq⟩ := exists_walk cB hvB
  refine ⟨p, q, hp0, hq0, fun i => ⟨hM _ _ (hp i), hM _ _ (hq i)⟩, fun i j e => ?_⟩
  exact Set.disjoint_left.1 hd (hpA i) (e ▸ hqB j)

end TwoWalkers

theorem main : ∀ (N : List (List ℕ)) (u v : ℕ),
  (∀ w : ℕ, w < N.length → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length)) →
  u < N.length → v < N.length → u ≠ v →
  (∀ w : ℕ, w < N.length → ∃ x y z : ℕ, x ∈ N.getD w [] ∧ y ∈ N.getD w [] ∧ z ∈ N.getD w [] ∧
     x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) →
  ∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = v ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  TwoWalkers.row
    (fun _ _ _ _ _ _ _ _ h hac had hbc hbd hN => TwoWalkers.caseN_none_shared h hac had hbc hbd hN)
    (fun _ _ _ _ _ _ _ h hbd hN => TwoWalkers.caseN_one_shared h hbd hN)
-- github.com/jkivilin/pequalnp-related-findings · two-disjoint-endless-walks/lean/TwoWalkers.lean · wm__gh_jkivilin_36545d7c_24

end PEqualNP.Outside.L_lib_26158

private theorem wm__gh_jkivilin_36545d7c_24 : True := trivial

theorem PEqualNP.Outside.L_lib_26158 : ∀ (N : List (List ℕ)) (u v : ℕ),
  (∀ w : ℕ, w < N.length → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length)) →
  u < N.length → v < N.length → u ≠ v →
  (∀ w : ℕ, w < N.length → ∃ x y z : ℕ, x ∈ N.getD w [] ∧ y ∈ N.getD w [] ∧ z ∈ N.getD w [] ∧
     x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) →
  ∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = v ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := PEqualNP.Outside.L_lib_26158.main

#print axioms PEqualNP.Outside.L_lib_26158

-- End of two-disjoint-endless-walks/lean/TwoWalkers.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_36545d7c
