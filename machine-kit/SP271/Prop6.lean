import SP271.Within

/-
  machine-kit/SP271/Prop6.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_81ba8ebc.
-/

/-! Proposal 6: every finite-state transducer on bits (up to two output bits per step, one at the end) is
computed within `2 |x| + 3` steps. A source of `TM2OutputsInTime` witnesses. -/

namespace SP271

/-- The transducer's output, written with `List.foldl`. -/
def foldOut {Q : Type} (δ : Q → Bool → Q × Option Bool × Option Bool) (fin : Q → Option Bool)
    (q₀ : Q) (l : List Bool) : List Bool :=
  (l.foldl (fun (s : Q × List Bool) (a : Bool) =>
      ((δ s.1 a).1, s.2 ++ (δ s.1 a).2.1.toList ++ (δ s.1 a).2.2.toList)) (q₀, [])).2 ++
    (fin (l.foldl (fun (s : Q × List Bool) (a : Bool) =>
      ((δ s.1 a).1, s.2 ++ (δ s.1 a).2.1.toList ++ (δ s.1 a).2.2.toList)) (q₀, [])).1).toList

theorem foldOut_eq {Q : Type} (δ : Q → Bool → Q × Option Bool × Option Bool)
    (fin : Q → Option Bool) : ∀ (l : List Bool) (q : Q) (acc : List Bool),
    (l.foldl (fun (s : Q × List Bool) (a : Bool) =>
        ((δ s.1 a).1, s.2 ++ (δ s.1 a).2.1.toList ++ (δ s.1 a).2.2.toList)) (q, acc)).2 ++
      (fin (l.foldl (fun (s : Q × List Bool) (a : Bool) =>
        ((δ s.1 a).1, s.2 ++ (δ s.1 a).2.1.toList ++ (δ s.1 a).2.2.toList)) (q, acc)).1).toList =
      acc ++ Machines.fstRun2 δ fin q l
  | [], q, acc => by simp [Machines.fstRun2]
  | a :: l, q, acc => by
      rw [List.foldl_cons, foldOut_eq δ fin l]
      simp [Machines.fstRun2, List.append_assoc]

end SP271

theorem SP271.prop_transducer {Q : Type} [Fintype Q]
    (δ : Q → Bool → Q × Option Bool × Option Bool) (fin : Q → Option Bool) (q₀ : Q) :
    PEqualNP.CircuitLowerBounds.ComputableWithin (fun x : List Bool => x) (fun x : List Bool => x)
      (fun l : List Bool =>
        (l.foldl (fun (s : Q × List Bool) (a : Bool) =>
            ((δ s.1 a).1, s.2 ++ (δ s.1 a).2.1.toList ++ (δ s.1 a).2.2.toList)) (q₀, [])).2 ++
          (fin (l.foldl (fun (s : Q × List Bool) (a : Bool) =>
            ((δ s.1 a).1, s.2 ++ (δ s.1 a).2.1.toList ++ (δ s.1 a).2.2.toList)) (q₀, [])).1).toList)
      (fun l => 2 * l.length + 3) :=
  SP271.CW.fst2 δ fin q₀ (fun l => by simpa using SP271.foldOut_eq δ fin l q₀ [])

#print axioms SP271.prop_transducer

-- End of machine-kit/SP271/Prop6.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_81ba8ebc
