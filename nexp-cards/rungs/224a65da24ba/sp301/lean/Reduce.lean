import SP301.IO
import SP300.Vote

/-!
# Hub task 224a65da24ba, part 3: the map `L`, its circuit, and the reduction to a decision circuit

`K` has `2^(m+1)` elements and `φ` gives its coordinates. `L (x, y, z)` consists of `x` modulo `{0, 1}` and
`y + z` modulo `{0, lam}`, each as `m` coordinates. `reduce`: if the vote test with ratio `lam` has the two
counting properties and, for every shift, a circuit with at most `N` gates decides it on representatives, then
the statement of the task holds for this field.
-/

namespace SP301

open SP300

/-- The quotient by `{0, e}` in coordinates, using an index `i` with `e i = 1`. -/
def Qm {m : ℕ} (e : Fin (m + 1) → ZMod 2) (i : Fin (m + 1)) : (Fin (m + 1) → ZMod 2) →+ (Fin m → ZMod 2) where
  toFun v := fun j => v (i.succAbove j) + e (i.succAbove j) * v i
  map_zero' := by funext j; simp
  map_add' := by intro v v'; funext j; simp only [Pi.add_apply]; ring

/-- A representative of a class. -/
def rep {m : ℕ} (i : Fin (m + 1)) (u : Fin m → ZMod 2) : Fin (m + 1) → ZMod 2 := Fin.insertNth i (0 : ZMod 2) u

theorem Qm_rep {m : ℕ} (e : Fin (m + 1) → ZMod 2) (i : Fin (m + 1)) (u : Fin m → ZMod 2) :
    Qm e i (rep i u) = u := by
  funext j
  simp [Qm, rep]

theorem Qm_ker {m : ℕ} (e : Fin (m + 1) → ZMod 2) (i : Fin (m + 1)) (he : e i = 1) (v : Fin (m + 1) → ZMod 2)
    (hv : Qm e i v = 0) : v = 0 ∨ v = e := by
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hj : ∀ j : Fin m, v (i.succAbove j) + e (i.succAbove j) * v i = 0 := fun j => congrFun hv j
  rcases h01 (v i) with h | h
  · left
    funext y
    by_cases hy : y = i
    · rw [hy, h]; rfl
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hy
      have := hj z
      rw [h, mul_zero, add_zero] at this
      rw [this]; rfl
  · right
    funext y
    by_cases hy : y = i
    · rw [hy, h, he]
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hy
      have := hj z
      rw [h, mul_one] at this
      exact CharTwo.add_eq_zero.mp this

/-- The representative of the class of `v` is `v` or `v + e`. -/
theorem rep_Qm {m : ℕ} (e : Fin (m + 1) → ZMod 2) (i : Fin (m + 1)) (he : e i = 1) (v : Fin (m + 1) → ZMod 2) :
    rep i (Qm e i v) = v ∨ rep i (Qm e i v) = v + e := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h : Qm e i (rep i (Qm e i v) + v) = 0 := by
    rw [map_add, Qm_rep]
    funext j
    exact CharTwo.add_self_eq_zero _
  rcases Qm_ker e i he _ h with h' | h'
  · left
    funext j
    exact CharTwo.add_eq_zero.mp (congrFun h' j)
  · right
    funext j
    have := congrFun h' j
    simp only [Pi.add_apply] at this ⊢
    linear_combination this - v j * h2

/-- The two blocks of the output, as one index type. -/
def Eq2 (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * (m + 1) - 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

section field

variable {K : Type} [Field K] [Fintype K] {m : ℕ} (φ : K ≃+ (Fin (m + 1) → ZMod 2))

/-- `L` on coordinates. -/
def Lco (e d : Fin (m + 1) → ZMod 2) (i0 i1 : Fin (m + 1))
    (X : (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ Fin (m + 1) → ZMod 2) : Fin (2 * (m + 1) - 2) → ZMod 2 :=
  fun j => Sum.elim
    (fun j' : Fin m => X (Sum.inl (Sum.inl (i0.succAbove j'))) + e (i0.succAbove j') * X (Sum.inl (Sum.inl i0)))
    (fun j' : Fin m => (X (Sum.inl (Sum.inr (i1.succAbove j'))) + X (Sum.inr (i1.succAbove j'))) +
      d (i1.succAbove j') * (X (Sum.inl (Sum.inr i1)) + X (Sum.inr i1)))
    ((Eq2 m).symm j)

/-- The map `L` of the statement. -/
def Lmap (e d : Fin (m + 1) → ZMod 2) (i0 i1 : Fin (m + 1)) : K × K × K →+ (Fin (2 * (m + 1) - 2) → ZMod 2) where
  toFun u := Lco e d i0 i1 (Sum.elim (Sum.elim (φ u.1) (φ u.2.1)) (φ u.2.2))
  map_zero' := by
    funext j
    unfold Lco
    generalize (Eq2 m).symm j = t
    rcases t with j' | j' <;> simp
  map_add' := by
    intro u u'
    funext j
    show Lco e d i0 i1 _ j = Lco e d i0 i1 _ j + Lco e d i0 i1 _ j
    unfold Lco
    generalize (Eq2 m).symm j = t
    rcases t with j' | j' <;>
      simp only [Prod.fst_add, Prod.snd_add, map_add, Sum.elim_inl, Sum.elim_inr, Pi.add_apply] <;> ring

theorem Lmap_inl (e d : Fin (m + 1) → ZMod 2) (i0 i1 : Fin (m + 1)) (u : K × K × K) (j : Fin m) :
    Lmap φ e d i0 i1 u (Eq2 m (Sum.inl j)) = Qm e i0 (φ u.1) j := by
  show Lco e d i0 i1 _ _ = _
  unfold Lco
  rw [Equiv.symm_apply_apply]
  rfl

theorem Lmap_inr (e d : Fin (m + 1) → ZMod 2) (i0 i1 : Fin (m + 1)) (u : K × K × K) (j : Fin m) :
    Lmap φ e d i0 i1 u (Eq2 m (Sum.inr j)) = Qm d i1 (φ (u.2.1 + u.2.2)) j := by
  show Lco e d i0 i1 _ _ = _
  unfold Lco
  rw [Equiv.symm_apply_apply, map_add]
  rfl

theorem Lmap_surj (e d : Fin (m + 1) → ZMod 2) (i0 i1 : Fin (m + 1)) :
    Function.Surjective (Lmap φ e d i0 i1) := by
  intro t
  refine ⟨(φ.symm (rep i0 (fun j => t (Eq2 m (Sum.inl j)))), φ.symm (rep i1 (fun j => t (Eq2 m (Sum.inr j)))), 0), ?_⟩
  funext j
  obtain ⟨s, rfl⟩ := (Eq2 m).surjective j
  rcases s with j' | j'
  · rw [Lmap_inl]
    simp only [AddEquiv.apply_symm_apply]
    rw [Qm_rep]
  · rw [Lmap_inr]
    simp only [add_zero, AddEquiv.apply_symm_apply]
    rw [Qm_rep]

/-- **The circuit for `L`**: at most `3 (m + 1)` gates. -/
theorem Lco_circuit (e d : Fin (m + 1) → ZMod 2) (i0 i1 : Fin (m + 1)) :
    Cz ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ Fin (m + 1)) (Fin (2 * (m + 1) - 2)) (3 * (m + 1)) (Lco e d i0 i1) := by
  -- stage A: the coordinates of x, and of y + z
  have hA : Cz ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) (0 + ∑ _i : Fin (m + 1), 1)
      (fun X => Sum.elim (fun i => X (Sum.inl (Sum.inl i))) (fun i => X (Sum.inl (Sum.inr i)) + X (Sum.inr i))) :=
    Cz.pair (Cz.proj (fun i : Fin (m + 1) => Sum.inl (Sum.inl i)))
      (Cz.pi (fun _ => 1) _ (fun i => Cz.op2 (fun u v => u + v) (Sum.inl (Sum.inr i)) (Sum.inr i)))
  -- stage B: the two quotients
  have hB : Cz (Fin (m + 1) ⊕ Fin (m + 1)) (Fin m ⊕ Fin m) (∑ _j : Fin m ⊕ Fin m, 1)
      (fun Y => Sum.elim (fun j' : Fin m => Y (Sum.inl (i0.succAbove j')) + e (i0.succAbove j') * Y (Sum.inl i0))
        (fun j' : Fin m => Y (Sum.inr (i1.succAbove j')) + d (i1.succAbove j') * Y (Sum.inr i1))) := by
    refine Cz.pi (fun _ => 1) _ ?_
    rintro (j' | j')
    · exact Cz.op2 (fun u v => u + e (i0.succAbove j') * v) (Sum.inl (i0.succAbove j')) (Sum.inl i0)
    · exact Cz.op2 (fun u v => u + d (i1.succAbove j') * v) (Sum.inr (i1.succAbove j')) (Sum.inr i1)
  have hC := (hA.comp hB).reindex (fun j : Fin (2 * (m + 1) - 2) => (Eq2 m).symm j)
  refine (hC.mono ?_).congr (fun X j => ?_)
  · simp; omega
  · unfold Lco
    generalize (Eq2 m).symm j = t
    rcases t with j' | j' <;> rfl

variable [CharP K 2] [DecidableEq K]

/-- **The reduction.** -/
theorem reduce (hK : Fintype.card K = 2 ^ (m + 1)) (lam : K) (i0 i1 : Fin (m + 1)) (h0 : φ 1 i0 = 1)
    (h1 : φ lam i1 = 1)
    (hd : ∀ S : Finset (K × K), (∀ z, z ∈ S → test (m + 1) lam z.1 z.2) → 3 * S.card ≤ Fintype.card K ^ 2)
    (hl : ∀ (a : K) (Ls : Finset K), (∀ x, test (m + 1) lam x ((a ^ 2 + a) * x) → x ∈ Ls) →
      Fintype.card K < 2 * Ls.card)
    (N : ℕ) (hN : N + 1 ≤ 5 * (m + 1) ^ 3)
    (hcirc : ∀ s : K, ∃ D : (Fin m ⊕ Fin m → ZMod 2) → (Unit → ZMod 2), Cz (Fin m ⊕ Fin m) Unit N D ∧
      ∀ y, D y () = 1 ↔ test (m + 1) lam (φ.symm (rep i0 (fun j => y (Sum.inl j))))
        (φ.symm (rep i1 (fun j => y (Sum.inr j))) + s)) :
    ∃ L : K × K × K →+ (Fin (2 * (m + 1) - 2) → ZMod 2), Function.Surjective L ∧
      (∃ c : List Gt, c.length ≤ 3 * (m + 1) ∧ ∃ w : Fin (2 * (m + 1) - 2) → ℕ, ∀ (u : K × K × K) j,
        decide (L u j = 1) = (R (Bl (φ u.1) ++ Bl (φ u.2.1) ++ Bl (φ u.2.2)) c).getD (w j) false) ∧
      ∀ s : K, ∃ c : List Gt, c.length ≤ 5 * (m + 1) ^ 3 ∧
        (3 * (Finset.univ.filter fun u : K × K × K => (R (Bl (L u)) c).headD false = true).card ≤ (2 ^ (m + 1)) ^ 3 ∧
        ∀ a : K, 2 ^ (m + 1) <
          2 * (Finset.univ.filter fun x : K => (R (Bl (L (x, a * x, a ^ 2 * x + s))) c).headD false = true).card) := by
  refine ⟨Lmap φ (φ 1) (φ lam) i0 i1, Lmap_surj φ _ _ _ _, ?_, ?_⟩
  · obtain ⟨c, hc, w, hw⟩ := (Lco_circuit (φ 1) (φ lam) i0 i1).three
    exact ⟨c, hc, w, fun u j => hw (φ u.1) (φ u.2.1) (φ u.2.2) j⟩
  · intro s
    obtain ⟨D, hD, hspec⟩ := hcirc s
    have hD' : Cz (Fin (2 * (m + 1) - 2)) Unit (0 + N) (fun y => D (fun s' => y (Eq2 m s'))) :=
      (Cz.proj (fun s' : Fin m ⊕ Fin m => Eq2 m s')).comp hD
    rw [zero_add] at hD'
    obtain ⟨c, hc, hf⟩ := hD'.head
    refine ⟨c, hc.trans hN, ?_, ?_⟩
    -- the decision on L u is the test on (x, y + z + s)
    all_goals
      have key : ∀ u : K × K × K, ((R (Bl (Lmap φ (φ 1) (φ lam) i0 i1 u)) c).headD false = true ↔
          test (m + 1) lam u.1 (u.2.1 + u.2.2 + s)) := by
        intro u
        rw [hf, hspec]
        have e1 : (fun j => Lmap φ (φ 1) (φ lam) i0 i1 u (Eq2 m (Sum.inl j))) = Qm (φ 1) i0 (φ u.1) :=
          funext (Lmap_inl φ _ _ _ _ u)
        have e2 : (fun j => Lmap φ (φ 1) (φ lam) i0 i1 u (Eq2 m (Sum.inr j))) =
            Qm (φ lam) i1 (φ (u.2.1 + u.2.2)) := funext (Lmap_inr φ _ _ _ _ u)
        rw [e1, e2]
        have hx : φ.symm (rep i0 (Qm (φ 1) i0 (φ u.1))) = u.1 ∨
            φ.symm (rep i0 (Qm (φ 1) i0 (φ u.1))) = u.1 + 1 := by
          rcases rep_Qm (φ 1) i0 h0 (φ u.1) with h | h
          · left; rw [h, AddEquiv.symm_apply_apply]
          · right; rw [h, ← map_add, AddEquiv.symm_apply_apply]
        have hv : φ.symm (rep i1 (Qm (φ lam) i1 (φ (u.2.1 + u.2.2)))) = u.2.1 + u.2.2 ∨
            φ.symm (rep i1 (Qm (φ lam) i1 (φ (u.2.1 + u.2.2)))) = u.2.1 + u.2.2 + lam := by
          rcases rep_Qm (φ lam) i1 h1 (φ (u.2.1 + u.2.2)) with h | h
          · left; rw [h, AddEquiv.symm_apply_apply]
          · right; rw [h, ← map_add, AddEquiv.symm_apply_apply]
        have sv : ∀ x v : K, test (m + 1) lam x (v + lam + s) ↔ test (m + 1) lam x (v + s) := by
          intro x v
          have : v + lam + s = v + s + lam := by ring
          rw [this]; exact test_shift_v (m + 1) lam x (v + s)
        rcases hx with hx | hx <;> rcases hv with hv | hv <;> rw [hx, hv]
        · rw [sv]
        · exact test_shift_x (m + 1) lam u.1 _
        · rw [sv]; exact test_shift_x (m + 1) lam u.1 _
    · -- density
      have hfib : ∀ y : K, 3 * (Finset.univ.filter fun p : K × K =>
          (R (Bl (Lmap φ (φ 1) (φ lam) i0 i1 (p.1, y, p.2))) c).headD false = true).card ≤ Fintype.card K ^ 2 := by
        intro y
        have himg := hd ((Finset.univ.filter fun p : K × K =>
          (R (Bl (Lmap φ (φ 1) (φ lam) i0 i1 (p.1, y, p.2))) c).headD false = true).image
            (fun p => (p.1, y + p.2 + s))) (by
          intro z hz
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
          exact (key (p.1, y, p.2)).mp (Finset.mem_filter.mp hp).2)
        rwa [Finset.card_image_of_injective] at himg
        intro p p' hpp
        simp only [Prod.mk.injEq] at hpp
        refine Prod.ext hpp.1 ?_
        have := hpp.2
        exact add_left_cancel (add_right_cancel this)
      have hsum : (Finset.univ.filter fun u : K × K × K =>
          (R (Bl (Lmap φ (φ 1) (φ lam) i0 i1 u)) c).headD false = true).card =
          ∑ y : K, (Finset.univ.filter fun p : K × K =>
            (R (Bl (Lmap φ (φ 1) (φ lam) i0 i1 (p.1, y, p.2))) c).headD false = true).card := by
        simp only [Finset.card_filter]
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      rw [hsum, Finset.mul_sum]
      calc ∑ y : K, 3 * (Finset.univ.filter fun p : K × K =>
            (R (Bl (Lmap φ (φ 1) (φ lam) i0 i1 (p.1, y, p.2))) c).headD false = true).card
          ≤ ∑ _y : K, Fintype.card K ^ 2 := Finset.sum_le_sum fun y _ => hfib y
        _ = (2 ^ (m + 1)) ^ 3 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hK]; ring
    · -- lines
      intro a
      have := hl a (Finset.univ.filter fun x : K =>
        (R (Bl (Lmap φ (φ 1) (φ lam) i0 i1 (x, a * x, a ^ 2 * x + s))) c).headD false = true) (by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [key]
        have e : a * x + (a ^ 2 * x + s) + s = (a ^ 2 + a) * x := by
          have h2 : s + s = 0 := CharTwo.add_self_eq_zero s
          linear_combination h2
        show test (m + 1) lam x (a * x + (a ^ 2 * x + s) + s)
        rw [e]; exact hx)
      rwa [hK] at this

end field

end SP301

#print axioms SP301.reduce
