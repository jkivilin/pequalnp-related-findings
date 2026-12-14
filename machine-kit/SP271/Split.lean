import SP271.Bits

/-
  machine-kit/SP271/Split.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_30f9439d.
-/

/-!
# Splitting a string at a power of two, with a binary counter

`splitPow m w` walks along `w` with an `m`-bit counter and stops when the counter wraps, that is after
`2 ^ m` bits. It reports whether the wrap was reached, the rest of `w`, and the bits passed (reversed).
No unary copy of `2 ^ m` is ever written, so the function is polynomial-time in `|w|` whatever `m` is.
-/

namespace SP271

open PEqualNP.Library SP271.Machines

/-- The loop, recursively: counter `y`, remaining input, bits passed so far (reversed). -/
def sp : List Bool → List Bool → List Bool → Bool × List Bool × List Bool
  | _, [], A => (false, [], A)
  | y, b :: W, A => if isZeroS (incS y) = true then (true, W, b :: A) else sp (incS y) W (b :: A)

/-- One step of the loop on the string code `pr [done] (pr y (pr W A))`. -/
def step1 (z : List Bool) : List Bool :=
  if (fstS z).headD false = true then z
  else if (fstS (sndS (sndS z))).isEmpty = true then z
  else pr [isZeroS (incS (fstS (sndS z)))] (pr (incS (fstS (sndS z)))
    (pr (fstS (sndS (sndS z))).tail
      ([(fstS (sndS (sndS z))).headD false] ++ sndS (sndS (sndS z)))))

theorem PT.step1 : PT SP271.step1 := by
  have hy : PT (fun z => fstS (sndS z)) := PT.fst.comp PT.snd
  have hW : PT (fun z => fstS (sndS (sndS z))) := PT.fst.comp (PT.snd.comp PT.snd)
  have hA : PT (fun z => sndS (sndS (sndS z))) := PT.snd.comp (PT.snd.comp PT.snd)
  have h1 : PT (fun z => [(fstS z).headD false]) := PT.head.comp PT.fst
  have h2 : PT (fun z => [(fstS (sndS (sndS z))).isEmpty]) := PT.isEmpty.comp hW
  have h3 : PT (fun z => [SP271.isZeroS (SP271.incS (fstS (sndS z)))]) :=
    PT.isZeroS.comp (PT.incS.comp hy)
  have h4 : PT (fun z => [(fstS (sndS (sndS z))).headD false]) := PT.head.comp hW
  exact PT.ite h1 PT.id (PT.ite h2 PT.id (PT.pair h3 (PT.pair (PT.incS.comp hy)
    (PT.pair (PT.tail.comp hW) (PT.append h4 hA)))))

theorem step1_length (z : List Bool) : (step1 z).length ≤ z.length + 4 := by
  unfold step1
  split_ifs with h1 h2
  · omega
  · omega
  · have d1 := fst_decomp z
    have d2 := fst_decomp (sndS z)
    have d3 := fst_decomp (sndS (sndS z))
    have hne : (fstS (sndS (sndS z))).length ≠ 0 := by
      intro h0
      exact h2 (by simpa using List.length_eq_zero_iff.mp h0)
    simp only [pr_length, List.length_cons, List.length_nil, List.length_append, incS_length,
      List.length_tail]
    omega

theorem step1_done (y W A : List Bool) :
    step1 (pr [true] (pr y (pr W A))) = pr [true] (pr y (pr W A)) := by
  simp [step1]

theorem step1_nil (d : Bool) (y A : List Bool) :
    step1 (pr [d] (pr y (pr [] A))) = pr [d] (pr y (pr [] A)) := by
  simp [step1]

theorem step1_cons (y W A : List Bool) (b : Bool) :
    step1 (pr [false] (pr y (pr (b :: W) A))) =
      pr [isZeroS (incS y)] (pr (incS y) (pr W (b :: A))) := by
  simp [step1]

/-- The iterated step computes `sp`. -/
theorem step1_iter : ∀ (W y A : List Bool) (k : ℕ), W.length ≤ k →
    ∃ y', step1^[k] (pr [false] (pr y (pr W A))) =
      pr [(sp y W A).1] (pr y' (pr (sp y W A).2.1 (sp y W A).2.2))
  | [], y, A, k, _ => ⟨y, by
      rw [Function.iterate_fixed (step1_nil false y A)]; rfl⟩
  | b :: W, y, A, 0, h => by simp at h
  | b :: W, y, A, k + 1, h => by
      rw [Function.iterate_succ_apply, step1_cons]
      by_cases hz : isZeroS (incS y) = true
      · refine ⟨incS y, ?_⟩
        rw [hz, Function.iterate_fixed (step1_done _ _ _)]
        simp [sp, hz]
      · obtain ⟨y', hy'⟩ := step1_iter W (incS y) (b :: A) k (by simpa using h)
        refine ⟨y', ?_⟩
        have hz' : isZeroS (incS y) = false := by simpa using hz
        rw [hz', hy']
        simp [sp, hz']

/-- What `sp` returns: with `r = 2 ^ |y| - val y` steps to the wrap. -/
theorem sp_spec : ∀ (W y A : List Bool),
    (2 ^ y.length - val y ≤ W.length →
      sp y W A = (true, W.drop (2 ^ y.length - val y), (W.take (2 ^ y.length - val y)).reverse ++ A)) ∧
    (W.length < 2 ^ y.length - val y → sp y W A = (false, [], W.reverse ++ A))
  | [], y, A => by
      have := val_lt y
      constructor
      · intro h; simp at h; omega
      · intro _; simp [sp]
  | b :: W, y, A => by
      have hlt := val_lt y
      have hv := val_incS y
      obtain ⟨ih1, ih2⟩ := sp_spec W (incS y) (b :: A)
      rw [incS_length] at ih1 ih2
      by_cases hz : isZeroS (incS y) = true
      · have h0 := (isZeroS_iff _).mp hz
        rw [h0] at hv
        have hr : 2 ^ y.length - val y = 1 := by
          by_contra hne
          have : val y + 1 < 2 ^ y.length := by omega
          rw [Nat.mod_eq_of_lt this] at hv
          omega
        constructor
        · intro _; simp [sp, hz, hr]
        · intro h; simp at h; omega
      · have h0 : val (incS y) ≠ 0 := fun h' => hz ((isZeroS_iff _).mpr h')
        have hne : val y + 1 < 2 ^ y.length := by
          by_contra hge
          have : val y + 1 = 2 ^ y.length := by omega
          rw [this, Nat.mod_self] at hv
          exact h0 hv
        rw [Nat.mod_eq_of_lt hne] at hv
        have hr : 2 ^ y.length - val y = (2 ^ y.length - val (incS y)) + 1 := by omega
        constructor
        · intro h
          have h' : 2 ^ y.length - val (incS y) ≤ W.length := by simp at h; omega
          rw [sp, if_neg hz, ih1 h', hr]
          simp
        · intro h
          have h' : W.length < 2 ^ y.length - val (incS y) := by simp at h; omega
          rw [sp, if_neg hz, ih2 h']
          simp

theorem val_replicate_false (m : ℕ) : val (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, val, ih]

/-- Split at `2 ^ m`: `(reached, rest, passed reversed)`. -/
def splitPow (m : ℕ) (w : List Bool) : Bool × List Bool × List Bool :=
  sp (List.replicate m false) w []

theorem splitPow_ge (m : ℕ) (w : List Bool) (h : 2 ^ m ≤ w.length) :
    splitPow m w = (true, w.drop (2 ^ m), (w.take (2 ^ m)).reverse) := by
  have := (sp_spec w (List.replicate m false) []).1
  simp only [List.length_replicate, val_replicate_false, Nat.sub_zero, List.append_nil] at this
  exact this h

theorem splitPow_lt (m : ℕ) (w : List Bool) (h : w.length < 2 ^ m) :
    splitPow m w = (false, [], w.reverse) := by
  have := (sp_spec w (List.replicate m false) []).2
  simp only [List.length_replicate, val_replicate_false, Nat.sub_zero, List.append_nil] at this
  exact this h

/-- The split as a polynomial-time string function: `z ↦ pr [reached] (pr _ (pr rest passed))`, the counter
width being `|c z|` and the string split `w z`. -/
theorem PT.split {c w : List Bool → List Bool} (hc : PT c) (hw : PT w) :
    PT (fun z => SP271.step1^[(w z).length]
      (pr [false] (pr ((c z).map (fun _ => false)) (pr (w z) [])))) :=
  PT.iter_const PT.step1 4 step1_length
    (PT.pair (PT.const [false]) (PT.pair ((PT.map (fun _ => false)).comp hc)
      (PT.pair hw (PT.const [])))) hw

theorem split_run (c w : List Bool) :
    ∃ y', step1^[w.length] (pr [false] (pr (c.map (fun _ => false)) (pr w []))) =
      pr [(splitPow c.length w).1] (pr y' (pr (splitPow c.length w).2.1 (splitPow c.length w).2.2)) := by
  have h : c.map (fun _ => false) = List.replicate c.length false := by
    induction c with
    | nil => rfl
    | cons b c ih => simp [List.replicate_succ, ih]
  rw [h]
  exact step1_iter w _ [] w.length le_rfl

end SP271

#print axioms SP271.PT.split
#print axioms SP271.splitPow_ge
#print axioms SP271.split_run

-- End of machine-kit/SP271/Split.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_30f9439d
