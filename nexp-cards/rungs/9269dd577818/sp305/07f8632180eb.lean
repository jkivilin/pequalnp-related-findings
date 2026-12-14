import Mathlib

/-!
# Card 9269dd577818: a floor for quadratic measurements

`V`, `T` finite abelian groups and `Q : V → T` of degree at most 2 (`IsQuad`: the second difference does not
depend on the base point). If `2^(k-1) |T|^k < |V|`, there are `x` and directions `u_1, …, u_k`, each outside the
set of subset sums of the earlier ones, with `Q` constant on `x +` all subset sums (`floor`).
For `V = F_2^n`, `T = F_2^t`: a constant affine `k`-flat exists whenever `n ≥ t k + k`.
-/

namespace SP279

open scoped Classical

variable {V T : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup T] [Fintype T]

/-- Subset sums of a list of directions. -/
noncomputable def sums : List V → Finset V
  | [] => {0}
  | u :: l => sums l ∪ (sums l).image (· + u)

/-- Each direction lies outside the subset sums of the later ones in the list. -/
def Good : List V → Prop
  | [] => True
  | u :: l => u ∉ sums l ∧ Good l

omit [Fintype V] in
theorem zero_mem_sums (l : List V) : (0 : V) ∈ sums l := by
  induction l with
  | nil => simp [sums]
  | cons u l ih => simp only [sums, Finset.mem_union]; exact Or.inl ih

omit [Fintype V] in
theorem card_sums_le (l : List V) : (sums l).card ≤ 2 ^ l.length := by
  induction l with
  | nil => simp [sums]
  | cons u l ih =>
    simp only [sums, List.length_cons]
    refine le_trans (Finset.card_union_le _ _) ?_
    have := Finset.card_image_le (s := sums l) (f := (· + u))
    rw [pow_succ]; omega

/-- The second difference of `Q` at the origin. -/
def Bq (Q : V → T) (h s : V) : T := Q (h + s) - Q h - Q s + Q 0

/-- Degree at most 2. -/
def IsQuad (Q : V → T) : Prop := ∀ x h s : V, Q (x + h + s) - Q (x + h) - Q (x + s) + Q x = Bq Q h s

omit [Fintype V] [Fintype T] in
theorem Bq_add_left (Q : V → T) (hq : IsQuad Q) (h h' s : V) : Bq Q (h + h') s = Bq Q h s + Bq Q h' s := by
  have e := hq h' h s
  unfold Bq at *
  rw [show h + h' + s = h' + h + s by abel, show h + h' = h' + h by abel, ← e]
  abel

omit [Fintype V] [Fintype T] in
theorem Bq_comm (Q : V → T) (h s : V) : Bq Q h s = Bq Q s h := by
  unfold Bq; rw [add_comm h s]; abel

omit [Fintype V] [Fintype T] in
theorem Bq_add_right (Q : V → T) (hq : IsQuad Q) (h s s' : V) : Bq Q h (s + s') = Bq Q h s + Bq Q h s' := by
  rw [Bq_comm, Bq_add_left Q hq, Bq_comm Q s h, Bq_comm Q s' h]

omit [Fintype V] [Fintype T] in
theorem Bq_zero_right (Q : V → T) (h : V) : Bq Q h 0 = 0 := by
  unfold Bq; simp

/-- `h ↦ Bq Q h u` as an additive map. -/
def Bhom (Q : V → T) (hq : IsQuad Q) (u : V) : V →+ T :=
  AddMonoidHom.mk' (fun h => Bq Q h u) (fun a b => Bq_add_left Q hq a b u)

omit [Fintype V] [Fintype T] in
theorem Bhom_apply (Q : V → T) (hq : IsQuad Q) (u h : V) : Bhom Q hq u h = Bq Q h u := rfl

/-- Base points of constant cubes with directions `l`. -/
noncomputable def Aset (Q : V → T) (l : List V) : Finset V :=
  Finset.univ.filter fun x => ∀ s ∈ sums l, Q (x + s) = Q x

/-- Elements perpendicular to every direction of `l`. -/
noncomputable def Kset (Q : V → T) (l : List V) : Finset V :=
  Finset.univ.filter fun h => ∀ u ∈ l, Bq Q h u = 0

theorem mem_Aset (Q : V → T) (l : List V) (x : V) : x ∈ Aset Q l ↔ ∀ s ∈ sums l, Q (x + s) = Q x := by
  simp [Aset]

theorem mem_Kset (Q : V → T) (l : List V) (h : V) : h ∈ Kset Q l ↔ ∀ u ∈ l, Bq Q h u = 0 := by
  simp [Kset]

/-- Pigeonhole: some fibre has at least the average size. -/
theorem exists_big_fibre (S : Finset V) (f : V → T) : ∃ c : T, S.card ≤ (S.filter fun x => f x = c).card * Fintype.card T := by
  by_contra hno
  push_neg at hno
  have hsum : S.card = ∑ c : T, (S.filter fun x => f x = c).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))
  have hT : (Finset.univ : Finset T).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hlt : ∑ c : T, (S.filter fun x => f x = c).card * Fintype.card T < ∑ _c : T, S.card :=
    Finset.sum_lt_sum_of_nonempty hT (fun c _ => hno c)
  rw [← Finset.sum_mul, ← hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
  exact lt_irrefl _ hlt

theorem Kset_card (Q : V → T) (hq : IsQuad Q) (l : List V) :
    Fintype.card V ≤ (Kset Q l).card * Fintype.card T ^ l.length := by
  induction l with
  | nil =>
    have : Kset Q ([] : List V) = Finset.univ := by ext h; simp [Kset]
    rw [this, Finset.card_univ]; simp
  | cons u l ih =>
    obtain ⟨c, hc⟩ := exists_big_fibre (Kset Q l) (fun h => Bq Q h u)
    have h0 : (0 : V) ∈ Kset Q l := by
      rw [mem_Kset]; intro u' _
      rw [Bq_comm, Bq_zero_right]
    have hpos : 0 < ((Kset Q l).filter fun h => Bq Q h u = c).card := by
      by_contra hz
      have : ((Kset Q l).filter fun h => Bq Q h u = c).card = 0 := by omega
      rw [this, zero_mul] at hc
      have := Finset.card_pos.mpr ⟨0, h0⟩
      omega
    obtain ⟨h0', hh0⟩ := Finset.card_pos.mp hpos
    obtain ⟨hk0, hc0⟩ := Finset.mem_filter.mp hh0
    have hinj : ((Kset Q l).filter fun h => Bq Q h u = c).card ≤ (Kset Q (u :: l)).card := by
      refine Finset.card_le_card_of_injOn (fun h => h - h0') ?_ ?_
      · intro h hh
        obtain ⟨hk, hcc⟩ := Finset.mem_filter.mp hh
        show h - h0' ∈ Kset Q (u :: l)
        rw [mem_Kset]
        intro u' hu'
        rw [← Bhom_apply Q hq, map_sub, Bhom_apply, Bhom_apply]
        rcases List.mem_cons.mp hu' with rfl | hmem
        · rw [hcc, hc0, sub_self]
        · rw [(mem_Kset Q l h).mp hk u' hmem, (mem_Kset Q l h0').mp hk0 u' hmem, sub_self]
      · intro a _ b _ hab
        exact sub_left_injective hab
    calc Fintype.card V ≤ (Kset Q l).card * Fintype.card T ^ l.length := ih
      _ ≤ ((Kset Q l).filter fun h => Bq Q h u = c).card * Fintype.card T * Fintype.card T ^ l.length :=
        Nat.mul_le_mul_right _ hc
      _ ≤ (Kset Q (u :: l)).card * Fintype.card T * Fintype.card T ^ l.length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hinj)
      _ = (Kset Q (u :: l)).card * Fintype.card T ^ (u :: l).length := by
        rw [List.length_cons, pow_succ]; ring

omit [Fintype V] [Fintype T] in
theorem Bq_sums_zero (Q : V → T) (hq : IsQuad Q) (l : List V) (h : V) (hh : ∀ u ∈ l, Bq Q h u = 0) :
    ∀ s ∈ sums l, Bq Q h s = 0 := by
  induction l with
  | nil =>
    intro s hs
    simp only [sums, Finset.mem_singleton] at hs
    rw [hs, Bq_zero_right]
  | cons u l ih =>
    intro s hs
    simp only [sums, Finset.mem_union, Finset.mem_image] at hs
    have ih' := ih (fun u' hu' => hh u' (List.mem_cons_of_mem u hu'))
    rcases hs with hs | ⟨s', hs', rfl⟩
    · exact ih' s hs
    · rw [Bq_add_right Q hq, ih' s' hs', hh u (List.mem_cons_self), add_zero]

/-- A nonempty set of base points has at least `|V| / |T|^j` elements. -/
theorem Aset_card (Q : V → T) (hq : IsQuad Q) (l : List V) (hne : (Aset Q l).Nonempty) :
    Fintype.card V ≤ (Aset Q l).card * Fintype.card T ^ l.length := by
  obtain ⟨x0, hx0⟩ := hne
  have hle : (Kset Q l).card ≤ (Aset Q l).card := by
    refine Finset.card_le_card_of_injOn (fun h => x0 + h) ?_ ?_
    · intro h hh
      show x0 + h ∈ Aset Q l
      rw [mem_Aset]
      intro s hs
      have e := hq x0 h s
      rw [Bq_sums_zero Q hq l h ((mem_Kset Q l h).mp hh) s hs, (mem_Aset Q l x0).mp hx0 s hs] at e
      have : Q (x0 + h + s) - Q (x0 + h) = 0 := by
        have e' : Q (x0 + h + s) - Q (x0 + h) - Q x0 + Q x0 = 0 := e
        rw [sub_add_cancel] at e'
        exact e'
      exact sub_eq_zero.mp this
    · intro a _ b _ hab
      exact add_left_cancel hab
  exact le_trans (Kset_card Q hq l) (Nat.mul_le_mul_right _ hle)

/-- One more direction. -/
theorem extend (Q : V → T) (hq : IsQuad Q) (l : List V) (hne : (Aset Q l).Nonempty)
    (hbig : 2 ^ l.length * Fintype.card T ^ (l.length + 1) < Fintype.card V) :
    ∃ u : V, u ∉ sums l ∧ (Aset Q (u :: l)).Nonempty := by
  have hcos := Aset_card Q hq l hne
  obtain ⟨c, hc⟩ := exists_big_fibre (Aset Q l) Q
  have hlarge : 2 ^ l.length < ((Aset Q l).filter fun x => Q x = c).card := by
    have h1 : Fintype.card V ≤ ((Aset Q l).filter fun x => Q x = c).card * Fintype.card T ^ (l.length + 1) := by
      calc Fintype.card V ≤ (Aset Q l).card * Fintype.card T ^ l.length := hcos
        _ ≤ ((Aset Q l).filter fun x => Q x = c).card * Fintype.card T * Fintype.card T ^ l.length :=
          Nat.mul_le_mul_right _ hc
        _ = ((Aset Q l).filter fun x => Q x = c).card * Fintype.card T ^ (l.length + 1) := by
          rw [pow_succ]; ring
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hbig h1)
  have hpos : 0 < ((Aset Q l).filter fun x => Q x = c).card := lt_of_le_of_lt (Nat.zero_le _) hlarge
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hxA, hxc⟩ := Finset.mem_filter.mp hx
  have hex : ∃ x' ∈ (Aset Q l).filter (fun x => Q x = c), x' - x ∉ sums l := by
    by_contra hno
    push_neg at hno
    have hsub : ((Aset Q l).filter fun x => Q x = c).image (fun x' => x' - x) ⊆ sums l := by
      intro y hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy
      exact hno x' hx'
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (sub_left_injective)] at h1
    have h2 := card_sums_le l
    omega
  obtain ⟨x', hx', hu⟩ := hex
  obtain ⟨hx'A, hx'c⟩ := Finset.mem_filter.mp hx'
  refine ⟨x' - x, hu, ⟨x, ?_⟩⟩
  rw [mem_Aset]
  intro s hs
  simp only [sums, Finset.mem_union, Finset.mem_image] at hs
  rcases hs with hs | ⟨s', hs', rfl⟩
  · exact (mem_Aset Q l x).mp hxA s hs
  · rw [show x + (s' + (x' - x)) = x' + s' by abel, (mem_Aset Q l x').mp hx'A s' hs', hx'c, hxc]

/-- **The floor.** If `2^(k-1) |T|^k < |V|`, a map of degree at most 2 is constant on a cube with `k` directions,
each outside the subset sums of the others chosen before it. -/
theorem floor (Q : V → T) (hq : IsQuad Q) (k : ℕ) (hk : 1 ≤ k)
    (hbig : 2 ^ (k - 1) * Fintype.card T ^ k < Fintype.card V) :
    ∃ (x : V) (l : List V), l.length = k ∧ Good l ∧ ∀ s ∈ sums l, Q (x + s) = Q x := by
  have hT : 1 ≤ Fintype.card T := Fintype.card_pos
  have main : ∀ j : ℕ, j ≤ k → ∃ l : List V, l.length = j ∧ Good l ∧ (Aset Q l).Nonempty := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], rfl, trivial, ⟨0, ?_⟩⟩
      rw [mem_Aset]
      intro s hs
      simp only [sums, Finset.mem_singleton] at hs
      rw [hs, add_zero]
    | succ j ih =>
      intro hj
      obtain ⟨l, hl, hg, hne⟩ := ih (by omega)
      have hb : 2 ^ l.length * Fintype.card T ^ (l.length + 1) < Fintype.card V := by
        rw [hl]
        refine lt_of_le_of_lt ?_ hbig
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right hT (by omega))
      obtain ⟨u, hu, hne'⟩ := extend Q hq l hne hb
      exact ⟨u :: l, by rw [List.length_cons, hl], ⟨hu, hg⟩, hne'⟩
  obtain ⟨l, hl, hg, ⟨x, hx⟩⟩ := main k le_rfl
  exact ⟨x, l, hl, hg, (mem_Aset Q l x).mp hx⟩

end SP279


namespace SP279

/-- For a good list over the two-element field the directions are linearly independent and their span lies in
the set of subset sums. -/
theorem good_li {n : ℕ} : ∀ l : List (Fin n → ZMod 2), Good l →
    LinearIndependent (ZMod 2) (fun i : Fin l.length => l.get i) ∧
    ∀ v, v ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin l.length => l.get i) → v ∈ sums l := by
  intro l
  induction l with
  | nil =>
    intro _
    haveI : IsEmpty (Fin ([] : List (Fin n → ZMod 2)).length) := inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨linearIndependent_empty_type, ?_⟩
    intro v hv
    have hr : (Set.range fun i : Fin ([] : List (Fin n → ZMod 2)).length => ([] : List (Fin n → ZMod 2)).get i) = ∅ :=
      Set.range_eq_empty _
    rw [hr, Submodule.span_empty, Submodule.mem_bot] at hv
    rw [hv]; exact zero_mem_sums _
  | cons u l ih =>
    intro hg
    obtain ⟨hu, hgl⟩ := hg
    obtain ⟨hli, hsp⟩ := ih hgl
    have hcons : (fun i : Fin (u :: l).length => (u :: l).get i) =
        Fin.cons u (fun i : Fin l.length => l.get i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have hrange : (Set.range fun i : Fin (u :: l).length => (u :: l).get i) =
        insert u (Set.range fun i : Fin l.length => l.get i) := by
      rw [hcons]
      ext v
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · left; rfl
        · right; exact ⟨j, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hcons, linearIndependent_finCons]
      exact ⟨hli, fun h => hu (hsp u h)⟩
    · intro v hv
      rw [hrange, Submodule.mem_span_insert] at hv
      obtain ⟨a, z, hz, rfl⟩ := hv
      have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      simp only [sums, Finset.mem_union, Finset.mem_image]
      rcases h01 a with rfl | rfl
      · left; rw [zero_smul, zero_add]; exact hsp z hz
      · right; exact ⟨z, hsp z hz, by rw [one_smul, add_comm]⟩

end SP279

/-- Hub task 07f8632180eb. -/
theorem X : ∀ n t k : ℕ, t * k + k ≤ n → ∀ Q : (Fin n → ZMod 2) → (Fin t → ZMod 2), (∀ x h s : Fin n → ZMod 2, Q (x + h + s) - Q (x + h) - Q (x + s) + Q x = Q (h + s) - Q h - Q s + Q 0) → ∃ x : Fin n → ZMod 2, ∃ u : Fin k → (Fin n → ZMod 2), LinearIndependent (ZMod 2) u ∧ ∀ S : Finset (Fin k), Q (x + ∑ i ∈ S, u i) = Q x := by
  intro n t k hn Q hq
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun i => i.elim0, linearIndependent_empty_type, ?_⟩
    intro S
    rw [Finset.eq_empty_of_isEmpty S, Finset.sum_empty, add_zero]
  · have hbig : 2 ^ (k - 1) * Fintype.card (Fin t → ZMod 2) ^ k < Fintype.card (Fin n → ZMod 2) := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨x, l, hl, hg, hx⟩ := SP279.floor Q (fun x h s => hq x h s) k hk hbig
    obtain ⟨hli, hsp⟩ := SP279.good_li l hg
    refine ⟨x, fun i => l.get (Fin.cast hl.symm i), hli.comp _ (Fin.cast_injective _), ?_⟩
    intro S
    apply hx
    apply hsp
    exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨Fin.cast hl.symm i, rfl⟩)
