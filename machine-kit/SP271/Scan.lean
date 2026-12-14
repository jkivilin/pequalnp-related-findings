import SP271.Split

/-
  machine-kit/SP271/Scan.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_da73a922.
-/

/-!
# Scanning a table with one witness slot per row, a black-box decider run on each positive row

State: remaining table bits `T`, remaining slots `Sl` (nested `pr` code: `pr w₀ (pr w₁ ...)`), the row index
`y` as a fixed-width binary counter, a down-counter `c`, an `ok` flag and a length bound `Bd`.
A row with bit `true` passes when its slot holds a word no longer than `Bd` that the decider `fR` accepts
together with the row index; each such row decrements `c`.
-/

namespace SP271

open PEqualNP.Library SP271.Machines

variable (fR : List Bool × List Bool → Bool)

/-- The check made on one row. -/
def chk (Bd : List Bool) (b : Bool) (y w0 : List Bool) : Bool :=
  !b || (decide (w0.length ≤ Bd.length) && fR (y, w0))

/-- The scan, recursively: `(all rows passed, final counter)`. -/
def run2 (Bd : List Bool) : List Bool → List Bool → List Bool → List Bool → Bool × List Bool
  | [], _, _, c => (true, c)
  | b :: T, Sl, y, c =>
    (chk fR Bd b y (fstS Sl) &&
      (run2 Bd T (sndS Sl) (incS y) (if b = true then decS c else c)).1,
     (run2 Bd T (sndS Sl) (incS y) (if b = true then decS c else c)).2)

/-- The state code. -/
def enc2 (T Sl y c : List Bool) (ok : Bool) (Bd : List Bool) : List Bool :=
  pr T (pr Sl (pr y (pr c (pr [ok] Bd))))

/-- One step of the scan on the state code. -/
def step2 (z : List Bool) : List Bool :=
  if (fstS z).isEmpty = true then z
  else pr (fstS z).tail (pr (sndS (fstS (sndS z))) (pr (incS (fstS (sndS (sndS z))))
    (pr (if (fstS z).headD false = true then decS (fstS (sndS (sndS (sndS z))))
          else fstS (sndS (sndS (sndS z))))
      (pr [(fstS (sndS (sndS (sndS (sndS z))))).headD false &&
            chk fR (sndS (sndS (sndS (sndS (sndS z))))) ((fstS z).headD false)
              (fstS (sndS (sndS z))) (fstS (fstS (sndS z)))]
        (sndS (sndS (sndS (sndS (sndS z)))))))))

theorem PT.step2 (hR : ComputableInPolyTime encodePair Computability.encodeBool fR) :
    PT (SP271.step2 fR) := by
  have hT : PT (fun z => fstS z) := PT.fst
  have hSl : PT (fun z => fstS (sndS z)) := PT.fst.comp PT.snd
  have hy : PT (fun z => fstS (sndS (sndS z))) := PT.fst.comp (PT.snd.comp PT.snd)
  have hr3 : PT (fun z => sndS (sndS (sndS z))) := PT.snd.comp (PT.snd.comp PT.snd)
  have hc : PT (fun z => fstS (sndS (sndS (sndS z)))) := PT.fst.comp hr3
  have hr4 : PT (fun z => sndS (sndS (sndS (sndS z)))) := PT.snd.comp hr3
  have hok : PT (fun z => fstS (sndS (sndS (sndS (sndS z))))) := PT.fst.comp hr4
  have hBd : PT (fun z => sndS (sndS (sndS (sndS (sndS z))))) := PT.snd.comp hr4
  have hw0 : PT (fun z => fstS (fstS (sndS z))) := PT.fst.comp hSl
  have hhd : PT (fun z => [(fstS z).headD false]) := PT.head.comp hT
  have hemp : PT (fun z => [(fstS z).isEmpty]) := PT.isEmpty.comp hT
  have hokb : PT (fun z => [(fstS (sndS (sndS (sndS (sndS z))))).headD false]) := PT.head.comp hok
  have hL : PT (fun z => [decide ((fstS (fstS (sndS z))).length ≤
      (sndS (sndS (sndS (sndS (sndS z))))).length)]) := PT.lenLE hBd hw0
  have hF : PT (fun z => [fR (fstS (sndS (sndS z)), fstS (fstS (sndS z)))]) :=
    PT.of_pair₂ (H := fun p => [fR p]) (cpt_of_bool hR) hy hw0
  have hchk : PT (fun z => [chk fR (sndS (sndS (sndS (sndS (sndS z))))) ((fstS z).headD false)
      (fstS (sndS (sndS z))) (fstS (fstS (sndS z)))]) := by
    refine (PT.ite hhd (PT.and hL hF) (PT.const [true])).congr ?_
    intro z
    cases h : (fstS z).headD false <;> simp [chk]
  have hc' : PT (fun z => if (fstS z).headD false = true then SP271.decS (fstS (sndS (sndS (sndS z))))
      else fstS (sndS (sndS (sndS z)))) := PT.ite hhd (PT.decS.comp hc) hc
  exact PT.ite hemp PT.id (PT.pair (PT.tail.comp hT) (PT.pair (PT.snd.comp hSl)
    (PT.pair (PT.incS.comp hy) (PT.pair hc' (PT.pair (PT.and hokb hchk) hBd)))))

theorem step2_length (z : List Bool) : (step2 fR z).length ≤ z.length + 5 := by
  unfold step2
  split_ifs with h1 h2
  · omega
  · have d1 := fst_decomp z
    have d2 := fst_decomp (sndS z)
    have d3 := fst_decomp (sndS (sndS z))
    have d4 := fst_decomp (sndS (sndS (sndS z)))
    have d5 := fst_decomp (sndS (sndS (sndS (sndS z))))
    have d6 := sndS_length (fstS (sndS z))
    have hne : (fstS z).length ≠ 0 := by
      intro h0
      exact h1 (by simpa using List.length_eq_zero_iff.mp h0)
    simp only [pr_length, List.length_cons, List.length_nil, incS_length, decS_length,
      List.length_tail]
    omega
  · have d1 := fst_decomp z
    have d2 := fst_decomp (sndS z)
    have d3 := fst_decomp (sndS (sndS z))
    have d4 := fst_decomp (sndS (sndS (sndS z)))
    have d5 := fst_decomp (sndS (sndS (sndS (sndS z))))
    have d6 := sndS_length (fstS (sndS z))
    have hne : (fstS z).length ≠ 0 := by
      intro h0
      exact h1 (by simpa using List.length_eq_zero_iff.mp h0)
    simp only [pr_length, List.length_cons, List.length_nil, incS_length,
      List.length_tail]
    omega

theorem step2_nil (Sl y c : List Bool) (ok : Bool) (Bd : List Bool) :
    step2 fR (enc2 [] Sl y c ok Bd) = enc2 [] Sl y c ok Bd := by
  simp [step2, enc2]

theorem step2_cons (b : Bool) (T Sl y c : List Bool) (ok : Bool) (Bd : List Bool) :
    step2 fR (enc2 (b :: T) Sl y c ok Bd) =
      enc2 T (sndS Sl) (incS y) (if b = true then decS c else c)
        (ok && chk fR Bd b y (fstS Sl)) Bd := by
  simp [step2, enc2]

/-- The iterated step computes `run2`. -/
theorem step2_iter (Bd : List Bool) : ∀ (T Sl y c : List Bool) (ok : Bool),
    ∃ Sl' y', (step2 fR)^[T.length] (enc2 T Sl y c ok Bd) =
      enc2 [] Sl' y' (run2 fR Bd T Sl y c).2 (ok && (run2 fR Bd T Sl y c).1) Bd
  | [], Sl, y, c, ok => ⟨Sl, y, by simp [run2]⟩
  | b :: T, Sl, y, c, ok => by
      obtain ⟨Sl', y', h⟩ := step2_iter Bd T (sndS Sl) (incS y) (if b = true then decS c else c)
        (ok && chk fR Bd b y (fstS Sl))
      refine ⟨Sl', y', ?_⟩
      rw [List.length_cons, Function.iterate_succ_apply, step2_cons, h]
      simp [run2, Bool.and_assoc]

/-- The final counter. -/
theorem run2_val (Bd : List Bool) : ∀ (T Sl y c : List Bool),
    val (run2 fR Bd T Sl y c).2 = val c - T.count true
  | [], _, _, c => by simp [run2]
  | b :: T, Sl, y, c => by
      rw [run2, run2_val Bd T]
      cases b
      · simp
      · simp [val_decS]; omega

/-- Soundness of the scan: every positive row has an accepted word within the bound. -/
theorem run2_sound (Bd : List Bool) : ∀ (T Sl y c : List Bool),
    (run2 fR Bd T Sl y c).1 = true → ∀ (i : ℕ) (hi : i < T.length), T[i] = true →
      ∃ w0 : List Bool, w0.length ≤ Bd.length ∧ fR (incS^[i] y, w0) = true
  | [], _, _, _ => fun _ i hi => by simp at hi
  | b :: T, Sl, y, c => by
      intro h i hi hb
      rw [run2] at h
      simp only [Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hb
        refine ⟨fstS Sl, ?_⟩
        have := h.1
        simp only [chk, hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
        simpa using this
      | succ i =>
        simp only [List.getElem_cons_succ] at hb
        have := run2_sound Bd T (sndS Sl) (incS y) _ h.2 i (by simpa using hi) hb
        simpa [Function.iterate_succ_apply] using this

/-- Completeness of the scan: with good words in the slots, every row passes. -/
theorem run2_complete (Bd : List Bool) : ∀ (T : List Bool) (ws : List (List Bool)) (y c : List Bool),
    ws.length = T.length →
    (∀ (i : ℕ) (h1 : i < T.length) (h2 : i < ws.length), T[i] = true →
      ws[i].length ≤ Bd.length ∧ fR (incS^[i] y, ws[i]) = true) →
    (run2 fR Bd T (ws.foldr pr []) y c).1 = true
  | [], _, _, _ => fun _ _ => by simp [run2]
  | b :: T, [], _, _ => fun h _ => by simp at h
  | b :: T, w0 :: ws, y, c => by
      intro hlen h
      rw [run2]
      simp only [List.foldr_cons, fstS_pr, sndS_pr, Bool.and_eq_true]
      constructor
      · cases hb : b
        · simp [chk]
        · have := h 0 (by simp) (by simp) (by simpa using hb)
          simpa [chk] using this
      · refine run2_complete Bd T ws (incS y) _ (by simpa using hlen) ?_
        intro i h1 h2 hb
        have := h (i + 1) (by simpa using h1) (by simpa using h2) (by simpa using hb)
        simpa [Function.iterate_succ_apply] using this

end SP271

#print axioms SP271.PT.step2
#print axioms SP271.step2_iter
#print axioms SP271.run2_sound
#print axioms SP271.run2_complete
#print axioms SP271.run2_val

-- End of machine-kit/SP271/Scan.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_da73a922
