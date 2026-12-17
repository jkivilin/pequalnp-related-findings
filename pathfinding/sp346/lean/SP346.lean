import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import PEqualNP.Defs.BinaryCircuit

/-
  pathfinding/sp346/lean/SP346.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_145600b5.
-/

/-!
# Side project 346: two small facts for the localization test

* `step_needs_fanin_two`: one gate of fan-in three (a MOD 2 gate on the house `Circuit`) computes the
  even parity of three bits; fixing the input it reads, to either value and up to negating the
  output, leaves a function with no circuit of zero gates over the full binary basis. So the counted
  elimination step "k readers of the fixed input, k gates fewer" holds only because readers have
  fan-in two.
* `sparse_const_subcube`: a function on `N` bits with fewer than `2 ^ k` true points is `false` on a
  whole subcube with `k` fixed coordinates (dimension `N - k`). So such a function is not an affine
  disperser for any dimension up to `N - k`.
-/

namespace SP346

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- Even parity of three bits. -/
def even3 (x : Fin 3 → Bool) : Bool :=
  decide ((List.ofFn x).count true % 2 = 0)

/-- The one-gate circuit: a MOD 2 gate reading wires 0, 1, 2; output wire 3. -/
def modGate : Circuit :=
  { gates := [{ op := GateOp.mod 2, inputs := [0, 1, 2] }], output := 3 }

theorem modGate_size : modGate.size = 1 := rfl

theorem modGate_fanin : ∀ g ∈ modGate.gates, g.inputs.length ≤ 3 := by
  intro g hg
  simp [modGate] at hg
  subst hg
  simp

theorem modGate_eval : ∀ x : Fin 3 → Bool, modGate.eval (List.ofFn x) = even3 x := by
  decide

/-- A circuit of zero binary gates computes `false` or one input bit. -/
theorem zero_gates_eval (C : BinaryCircuit) (h : C.size ≤ 0) (x : List Bool) :
    C.eval x = x.getD C.output false := by
  have hg : C.gates = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
  simp [BinaryCircuit.eval, BinaryCircuit.wires, hg]

/-- The step needs fan-in two: after fixing the last input of `modGate` (its only reader is
the MOD 2 gate), no binary circuit of zero gates computes the restriction, even up to negating the
output. -/
theorem step_needs_fanin_two :
    ∃ C : Circuit, C.size = 1 ∧ (∀ g ∈ C.gates, g.inputs.length ≤ 3) ∧
      (∀ x : Fin 3 → Bool, C.eval (List.ofFn x) = even3 x) ∧
      ∀ b c : Bool,
        ¬ HasBinarySize 2 (fun y : Fin 2 → Bool => xor (even3 (Fin.snoc y b)) c) 0 := by
  refine ⟨modGate, modGate_size, modGate_fanin, modGate_eval, ?_⟩
  rintro b c ⟨D, hD, hf⟩
  have e : ∀ y : Fin 2 → Bool, (List.ofFn y).getD D.output false =
      xor (even3 (Fin.snoc y b)) c := fun y => (zero_gates_eval D hD _).symm.trans (hf y)
  generalize D.output = o at e
  rcases o with _ | _ | o
  · cases b <;> cases c <;> exact absurd e (by decide)
  · cases b <;> cases c <;> exact absurd e (by decide)
  · have e' : ∀ y : Fin 2 → Bool, false = xor (even3 (Fin.snoc y b)) c := fun y => by
      rw [← e y]
      exact (List.getD_eq_default _ _ (by simp)).symm
    cases b <;> cases c <;> exact absurd e' (by decide)

/-- Sparse functions are constant on a large subcube: with fewer than `2 ^ k` true points, some
setting `a` of the first `k` coordinates makes the function `false` everywhere. -/
theorem sparse_const_subcube (N k : ℕ) (hk : k ≤ N) (f : (Fin N → Bool) → Bool)
    (hS : (Finset.univ.filter fun x : Fin N → Bool => f x = true).card < 2 ^ k) :
    ∃ a : Fin k → Bool, ∀ x : Fin N → Bool,
      (∀ i : Fin k, x (Fin.castLE hk i) = a i) → f x = false := by
  classical
  by_contra hne
  push Not at hne
  choose w hw using hne
  have hw' : ∀ a : Fin k → Bool, f (w a) = true ∧ ∀ i, w a (Fin.castLE hk i) = a i :=
    fun a => ⟨by simpa using (hw a).2, (hw a).1⟩
  have inj : Function.Injective w := by
    intro a a' h
    funext i
    rw [← (hw' a).2 i, ← (hw' a').2 i, h]
  have hle : (Finset.univ : Finset (Fin k → Bool)).card ≤
      (Finset.univ.filter fun x : Fin N → Bool => f x = true).card := by
    refine Finset.card_le_card_of_injOn w (fun a _ => ?_) (fun a _ a' _ h => inj h)
    simp [(hw' a).1]
  simp [Fintype.card_bool] at hle
  omega

end SP346

-- End of pathfinding/sp346/lean/SP346.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_145600b5
