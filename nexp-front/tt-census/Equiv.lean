import SP307.Main

/-!
# NEXP is inside the truth-table class, and the two lower bounds are equivalent
-/

namespace SP307

open PEqualNP.Library PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SP271 SP271.Machines

/-- One step of the table lookup on `pr counter table`: stop at zero, else decrement and drop one entry. -/
def lstep (s : List Bool) : List Bool :=
  if isZeroS (fstS s) = true then s else pr (decS (fstS s)) (sndS s).tail

theorem PT_lstep : PT lstep :=
  PT.ite (b := fun s => isZeroS (fstS s)) (PT.isZeroS.comp PT.fst) PT.id
    (PT.pair (PT.decS.comp PT.fst) (PT.tail.comp PT.snd))

theorem lstep_length (s : List Bool) : (lstep s).length ≤ s.length + 1 := by
  unfold lstep
  split_ifs
  · omega
  · have := fst_decomp s
    rw [pr_length, decS_length, List.length_tail]
    omega

theorem lstep_iter : ∀ (k : ℕ) (c t : List Bool),
    ∃ c' : List Bool, lstep^[k] (pr c t) = pr c' (t.drop (min k (val c))) := by
  intro k
  induction k with
  | zero => intro c t; exact ⟨c, by simp⟩
  | succ k ih =>
    intro c t
    rw [Function.iterate_succ_apply]
    by_cases hz : isZeroS c = true
    · have h0 : val c = 0 := (isZeroS_iff c).mp hz
      have hs : lstep (pr c t) = pr c t := by simp [lstep, hz]
      obtain ⟨c', hc'⟩ := ih c t
      rw [hs, hc', h0]
      exact ⟨c', by simp⟩
    · have h0 : val c ≠ 0 := fun h => hz ((isZeroS_iff c).mpr h)
      have hs : lstep (pr c t) = pr (decS c) t.tail := by simp [lstep, hz]
      obtain ⟨c', hc'⟩ := ih (decS c) t.tail
      rw [hs, hc', val_decS]
      refine ⟨c', ?_⟩
      congr 1
      rw [← List.drop_one, List.drop_drop]
      congr 1
      omega

/-- Table lookup: the entry of the table `sndS u` at the position written by `fstS u`. -/
def look (u : List Bool) : Bool := (sndS (lstep^[(sndS u).length] u)).headD false

theorem look_pr (x T : List Bool) : look (pr x T) = T.getD (val x) false := by
  unfold look
  rw [sndS_pr]
  obtain ⟨c', hc'⟩ := lstep_iter T.length x T
  rw [hc', sndS_pr]
  by_cases h : val x < T.length
  · rw [min_eq_right h.le]
    simp [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
  · rw [min_eq_left (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : T.length ≤ val x)]

theorem PT_look : PT (fun u => [look u]) :=
  PT.head.comp (PT.snd.comp (PT.iter_const PT_lstep 1 lstep_length PT.id PT.snd))

/-- **NEXP is contained in the truth-table class.** -/
theorem NEXP_sub_EXPttNP : NEXP ⊆ EXPttNP := by
  intro L hL
  refine ⟨L, hL, Polynomial.X, {q | look (pr q.1 q.2) = true}, dec_of_PT look PT_look, ?_⟩
  intro x T hT
  rw [Polynomial.eval_X] at hT
  obtain ⟨-, htab⟩ := hT
  show x ∈ L ↔ look (pr x T) = true
  rw [look_pr]
  have h := htab (fun i => x[i])
  have hx : List.ofFn (fun i : Fin x.length => x[i]) = x := List.ofFn_getElem
  have hv : tableIndex (fun i : Fin x.length => x[i]) = val x := by
    rw [← val_ofFn, hx]
  unfold tableFun at h
  rw [hx, hv] at h
  exact h.symm

/-- **The two lower bounds are equivalent.** -/
theorem lower_bound_iff :
    (∃ L : Language Bool, L ∈ NEXP ∧ L ∉ PPoly) ↔ (∃ L : Language Bool, L ∈ EXPttNP ∧ L ∉ PPoly) := by
  constructor
  · rintro ⟨L, hL, hn⟩
    exact ⟨L, NEXP_sub_EXPttNP hL, hn⟩
  · rintro ⟨L, hL, hn⟩
    by_contra hno
    have hsub : NEXP ⊆ PPoly := by
      intro L' hL'
      by_contra h
      exact hno ⟨L', hL', h⟩
    exact hn (main hsub hL)

end SP307

#print axioms SP307.NEXP_sub_EXPttNP
#print axioms SP307.lower_bound_iff
