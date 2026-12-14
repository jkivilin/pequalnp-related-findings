import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.Classes
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Library.Machines.Run
import PEqualNP.Library.Machines.Compose
import PEqualNP.Library.Machines.ComposeRun
import PEqualNP.Library.Machines.FirstG
import PEqualNP.Library.Machines.FirstGRun
import PEqualNP.Library.Machines.Transducer
import PEqualNP.Library.Machines.FilterMap
import PEqualNP.Library.Machines.AllTrue
import PEqualNP.Library.Machines.ConstList
import PEqualNP.Library.Machines.Pairing
import PEqualNP.Library.Machines.NormalForm

/-
  williams-transfer/WilliamsTransfer.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_8370a4d1.
-/

/-!
# The Williams transfer for unrestricted circuits, on the house definitions

`SatSpeedup k` is the algorithmic hypothesis: satisfiability of fan-in-two AND/OR/NOT circuits
with `n` inputs and encoding length at most `n ^ c + c` is decided within `2 ^ n / n ^ k` steps,
for every `c`, at all `n` from some `K` on. `Transfer` is the conditional theorem
`∃ k, SatSpeedup k → ¬ NEXP ⊆ PPoly`.
-/

namespace SP110

open PEqualNP.Library PEqualNP.CircuitLowerBounds

/-- The encoding of (number of inputs, circuit) used in the hub's Williams tree. -/
def E : ℕ × Circuit → List Bool := fun a =>
  encodeNat a.1 ++ encodeList (fun g : Gate =>
    encodeNat (GateOp.casesOn (motive := fun _ => ℕ) g.op 0 1 2 (fun q => q + 4) 3) ++
      encodeList encodeNat g.inputs) a.2.gates ++ encodeNat a.2.output

/-- AND, OR and NOT gates of fan-in at most two: the circuits of `SIZE` and `PPoly`. -/
def Fanin2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

/-- **The hypothesis.** One deterministic machine decides satisfiability of every `(n, C)` with
`C` of fan-in two and encoding length at most `n ^ c + c`, within `2 ^ n / n ^ k` steps when
`n ≥ K`; on all other inputs it only has to halt within `2 ^ K * (length + 2) ^ K` steps. -/
def SatSpeedup (k : ℕ) : Prop :=
  ∀ c : ℕ, ∃ K : ℕ, DecidableWithin E
    {a : ℕ × Circuit | (E a).length ≤ a.1 ^ c + c ∧ Fanin2 a.2 ∧
      ∃ x : Fin a.1 → Bool, a.2.eval (List.ofFn x) = true}
    (fun a => if K ≤ a.1 ∧ (E a).length ≤ a.1 ^ c + c then 2 ^ a.1 / a.1 ^ k
      else 2 ^ K * ((E a).length + 2) ^ K)

/-- **The conditional theorem**, in the form of Williams 2011, Theorem 1.3: a fixed polynomial
saving suffices. -/
def Transfer : Prop := ∃ k : ℕ, SatSpeedup k → ¬ (NEXP ⊆ PPoly)

/-- The form of Williams 2010, Theorem 1.1: every polynomial saving. -/
def TransferAll : Prop := (∀ k : ℕ, SatSpeedup k) → ¬ (NEXP ⊆ PPoly)

/-- Witness circuits: the conclusion of the hub's easy-witness lemma EW-TOP `250adfa58a66`. -/
def EasyWitness : Prop :=
  ∀ (R : Set (List Bool × List Bool)) (k : ℕ), DecidableInPolyTime encodePair R →
    ∃ p : Polynomial ℕ, ∀ x : List Bool,
      (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R) →
      ∃ (m l : ℕ) (C : Circuit), m ≤ p.eval x.length ∧ l ≤ 2 ^ m ∧ C.size ≤ p.eval x.length ∧
        (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
          g.inputs.length ≤ 2) ∧
        (x, List.ofFn (fun i : Fin l =>
          C.eval ((List.range m).map (fun b => Nat.testBit i.val b)))) ∈ R

/-- Hub statement `250adfa58a66` (EW-TOP), with its conclusion named. -/
def HubEW : Prop := NEXP ⊆ PPoly → EasyWitness

/-- Hub statement `c84d8158384c` (the nondeterministic time hierarchy step), reformatted. -/
def HubHier : Prop :=
  ∃ (L : Language Bool) (R : Set (List Bool × List Bool)) (b : ℕ),
    PEqualNP.Library.DecidableInTime PEqualNP.Library.encodePair R
      (fun m => (m + 1) * (Nat.log 2 (m + 2) + 1) ^ b + b) ∧
    (∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length = 2 ^ x.length ∧ (x, w) ∈ R) ∧
    ∀ (c : ℕ) (V : Set (List Bool × List Bool)),
      PEqualNP.CircuitLowerBounds.DecidableWithin
        (fun p : List Bool × List Bool =>
          PEqualNP.CircuitLowerBounds.encodeList (fun bit => [bit]) p.1 ++ p.2) V
        (fun p => 2 ^ p.1.length / (p.1.length + 1) ^ 2 + (p.1.length + p.2.length + 1) ^ c + c) →
      ¬ (∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ x.length ^ c + c ∧ (x, w) ∈ V)

/-- The number of inputs of the composed circuit: `n` plus `e` blocks of index bits. -/
def NN (c₀ n : ℕ) : ℕ := n + c₀ * (Nat.log 2 (n + 2) + 1)

/-- `L` reduces to unsatisfiability of fan-in-two circuits on `NN e n` inputs: `F (x, w)` is
always such a circuit; if it is unsatisfiable for some `w` then `x ∈ L`; and every `x ∈ L` has
a short `w` making it unsatisfiable. -/
def UnsatReduction (L : Language Bool) (e : ℕ) : Prop :=
  ∃ (cw : ℕ) (F : List Bool × List Bool → ℕ × Circuit), ComputableInPolyTime encodePair E F ∧
    (∀ x w : List Bool, (F (x, w)).1 = NN e x.length ∧ Fanin2 (F (x, w)).2) ∧
    (∀ x w : List Bool, (¬ ∃ y : Fin (F (x, w)).1 → Bool,
      (F (x, w)).2.eval (List.ofFn y) = true) → x ∈ L) ∧
    (∀ x : List Bool, x ∈ L → ∃ w : List Bool, w.length ≤ x.length ^ cw + cw ∧
      ¬ ∃ y : Fin (F (x, w)).1 → Bool, (F (x, w)).2.eval (List.ofFn y) = true)

/-- The reduction step for unrestricted circuits (the analogue of hub `b5288976bc46`): with
witness circuits, every language with a quasi-linear-time verifier and witnesses of length
`2 ^ n` reduces to circuit unsatisfiability; the number `e` does not depend on the circuits. -/
def Reduce : Prop :=
  ∀ (L : Language Bool) (R : Set (List Bool × List Bool)) (b : ℕ),
    DecidableInTime encodePair R (fun m => (m + 1) * (Nat.log 2 (m + 2) + 1) ^ b + b) →
    (∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length = 2 ^ x.length ∧ (x, w) ∈ R) →
    ∃ e : ℕ, EasyWitness → UnsatReduction L e

/-- The speed-up step for unrestricted circuits (the analogue of hub `52bd67b9ea53`): a
satisfiability algorithm saving `n ^ (e + 3)` turns an unsatisfiability reduction into a
verifier that beats the hierarchy bound. -/
def Speed : Prop :=
  ∀ (e : ℕ), SatSpeedup (e + 3) → ∀ (L : Language Bool), UnsatReduction L e →
    ∃ (c' : ℕ) (V : Set (List Bool × List Bool)),
      DecidableWithin (fun p : List Bool × List Bool => encodeList (fun bit => [bit]) p.1 ++ p.2) V
        (fun p => 2 ^ p.1.length / (p.1.length + 1) ^ 2 + (p.1.length + p.2.length + 1) ^ c' + c') ∧
      ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ x.length ^ c' + c' ∧ (x, w) ∈ V

/-- The transfer from the four steps. -/
theorem transfer_of_steps (hEW : HubEW) (hHier : HubHier) (hRed : Reduce) (hSpeed : Speed) :
    Transfer := by
  obtain ⟨L, R, b, hR, hL, hno⟩ := hHier
  obtain ⟨e, he⟩ := hRed L R b hR hL
  refine ⟨e + 3, fun hH hPP => ?_⟩
  obtain ⟨c', V, hV, hLV⟩ := hSpeed e hH L (he (hEW hPP))
  exact hno c' V hV hLV

theorem transferAll_of_transfer (h : Transfer) : TransferAll := by
  obtain ⟨k, hk⟩ := h
  exact fun hall => hk (hall k)

end SP110



/-! Hub statements, verbatim (generated from the public task JSON). -/

namespace SP110

/-- Hub statement `250adfa58a66`, verbatim. -/
def HubEWv : Prop :=
  PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly → ∀ (R : Set (List Bool × List Bool)) (k : ℕ), PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R → ∃ p : Polynomial ℕ, ∀ x : List Bool, (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R) → ∃ (m l : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), m ≤ p.eval x.length ∧ l ≤ 2 ^ m ∧ C.size ≤ p.eval x.length ∧ (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ g.inputs.length ≤ 2) ∧ (x, List.ofFn (fun i : Fin l => C.eval ((List.range m).map (fun b => Nat.testBit i.val b)))) ∈ R

/-- Hub statement `c84d8158384c`, verbatim. -/
def HubHierV : Prop :=
  ∃ (L : Language Bool) (R : Set (List Bool × List Bool)) (b : ℕ), PEqualNP.Library.DecidableInTime PEqualNP.Library.encodePair R (fun m => (m + 1) * (Nat.log 2 (m + 2) + 1) ^ b + b) ∧ (∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length = 2 ^ x.length ∧ (x, w) ∈ R) ∧ ∀ (c : ℕ) (V : Set (List Bool × List Bool)), PEqualNP.CircuitLowerBounds.DecidableWithin (fun p : List Bool × List Bool => PEqualNP.CircuitLowerBounds.encodeList (fun bit => [bit]) p.1 ++ p.2) V (fun p => 2 ^ p.1.length / (p.1.length + 1) ^ 2 + (p.1.length + p.2.length + 1) ^ c + c) → ¬ (∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ x.length ^ c + c ∧ (x, w) ∈ V)

/-- Hub statement `eab74cd33004`, verbatim. -/
def HubTab : Prop :=
  open PEqualNP.Library PEqualNP.CircuitLowerBounds in (∀ (L : Language Bool) (R : Set (List Bool × List Bool)) (b : ℕ), DecidableInTime encodePair R (fun m => (m + 1) * (Nat.log 2 (m + 2) + 1) ^ b + b) → (∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length = 2 ^ x.length ∧ (x, w) ∈ R) → ∃ (c₀ : ℕ) (idx₁ idx₂ idx₃ : List Bool × List Bool → List Bool) (chk : List Bool × List Bool → Bool), ComputableInPolyTime encodePair (fun y : List Bool => y) idx₁ ∧ ComputableInPolyTime encodePair (fun y : List Bool => y) idx₂ ∧ ComputableInPolyTime encodePair (fun y : List Bool => y) idx₃ ∧ ComputableInPolyTime encodePair Computability.encodeBool chk ∧ (∀ x i : List Bool, let N := x.length + c₀ * (Nat.log 2 (x.length + 2) + 1); i.length = N → (idx₁ (x, i)).length = N ∧ (idx₂ (x, i)).length = N ∧ (idx₃ (x, i)).length = N) ∧ ∀ x : List Bool, let N := x.length + c₀ * (Nat.log 2 (x.length + 2) + 1); x ∈ L ↔ ∃ tab : List Bool, tab.length = 2 ^ N ∧ ∀ i : List Bool, i.length = N → chk (x, tab.getD ((idx₁ (x, i)).foldr (fun bit acc => 2 * acc + if bit = true then 1 else 0) 0) false :: tab.getD ((idx₂ (x, i)).foldr (fun bit acc => 2 * acc + if bit = true then 1 else 0) 0) false :: tab.getD ((idx₃ (x, i)).foldr (fun bit acc => 2 * acc + if bit = true then 1 else 0) 0) false :: i) = true) ∧ ((∀ c₀ : ℕ, ∃ k : ℕ, ∀ n : ℕ, 2 ^ (n + c₀ * (Nat.log 2 (n + 2) + 1)) ≤ 2 ^ (n ^ k) + k) ∧ (∀ a b g : ℕ, ∃ c : ℕ, (∀ n : ℕ, n ^ b + b ≤ n ^ c + c) ∧ ∀ n N : ℕ, n ≤ N → ((n ^ a + a) + (n ^ b + b)) ^ g + g ≤ N ^ c + c))

/-- Hub statement `b673c13ac0a9`, verbatim. -/
def HubQ : Prop :=
  open PEqualNP.Library PEqualNP.CircuitLowerBounds in let E : ℕ × Circuit → List Bool := fun a => encodeNat a.1 ++ encodeList (fun g : Gate => encodeNat (GateOp.casesOn (motive := fun _ => ℕ) g.op 0 1 2 (fun q => q + 4) 3) ++ encodeList encodeNat g.inputs) a.2.gates ++ encodeNat a.2.output; let E1 : Circuit → List Bool := fun C => E (0, C); let z : Circuit := ⟨[], 0⟩; let I : List Bool → List Bool := fun y => y; ∀ (c0 : ℕ) (u v w : List Bool × List Bool → List Bool) (h : List Bool × List Bool → Bool), let N : List Bool → ℕ := fun x => x.length + c0 * (Nat.log 2 (x.length + 2) + 1); let d : List Bool → ℕ := fun b => b.foldr (fun t a => 2 * a + if t = true then 1 else 0) 0; ComputableInPolyTime encodePair I u → ComputableInPolyTime encodePair I v → ComputableInPolyTime encodePair I w → ComputableInPolyTime encodePair Computability.encodeBool h → (∀ x i : List Bool, i.length = N x → (u (x, i)).length = N x ∧ (v (x, i)).length = N x ∧ (w (x, i)).length = N x) → DecidableInPolyTime encodePair {p : List Bool × List Bool | p.2.length = 2 ^ N p.1 ∧ ∀ i : List Bool, i.length = N p.1 → h (p.1, p.2.getD (d (u (p.1, i))) false :: p.2.getD (d (v (p.1, i))) false :: p.2.getD (d (w (p.1, i))) false :: i) = true} ∧ ∃ (Q : List Bool → List Circuit) (c : ℕ), ComputableInPolyTime I (encodeList E1) Q ∧ ∀ x : List Bool, (Q x).length = 1 + 3 * N x ∧ (∀ q ∈ Q x, (∀ g ∈ q.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)) ∧ (encodeList E1 (Q x)).length ≤ x.length ^ c + c ∧ ∀ i : List Bool, i.length = N x → (∀ t1 t2 t3 : Bool, ((Q x).headD z).eval (t1 :: t2 :: t3 :: i) = h (x, t1 :: t2 :: t3 :: i)) ∧ ∀ k : ℕ, k < N x → ((Q x).getD (1 + k) z).eval i = (u (x, i)).getD k false ∧ ((Q x).getD (1 + N x + k) z).eval i = (v (x, i)).getD k false ∧ ((Q x).getD (1 + 2 * N x + k) z).eval i = (w (x, i)).getD k false

/-- Hub statement `1d59ea9dc9c3`, verbatim. -/
def HubG : Prop :=
  open PEqualNP.Library PEqualNP.CircuitLowerBounds in let E : ℕ × Circuit → List Bool := fun a => encodeNat a.1 ++ encodeList (fun g : Gate => encodeNat (GateOp.casesOn (motive := fun _ => ℕ) g.op 0 1 2 (fun q => q + 4) 3) ++ encodeList encodeNat g.inputs) a.2.gates ++ encodeNat a.2.output; let E1 : Circuit → List Bool := fun C => E (0, C); let z : Circuit := ⟨[], 0⟩; ∀ m : ℕ, ∃ (G : List Circuit × (ℕ × Circuit) → ℕ × Circuit) (c : ℕ), ComputableInPolyTime (fun p : List Circuit × (ℕ × Circuit) => encodeList E1 p.1 ++ E p.2) E G ∧ ∀ (N : ℕ) (qs : List Circuit) (l : ℕ) (C : Circuit), qs.length = 1 + 3 * N → (∀ q ∈ qs, (∀ g ∈ q.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)) → (∀ g ∈ C.gates, g.op ≠ GateOp.maj ∧ ∀ q : ℕ, g.op = GateOp.mod q → q = m) → (G (qs, (l, C))).1 = N ∧ (∀ g ∈ (G (qs, (l, C))).2.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧ (E (G (qs, (l, C)))).length ≤ ((encodeList E1 qs).length + (E (l, C)).length) ^ c + c ∧ ∀ y b₁ b₂ b₃ : List Bool, y.length = N → b₁.length = N → b₂.length = N → b₃.length = N → (∀ k : ℕ, k < N → ((qs.getD (1 + k) z).eval y = b₁.getD k false ∧ (qs.getD (1 + N + k) z).eval y = b₂.getD k false ∧ (qs.getD (1 + 2 * N + k) z).eval y = b₃.getD k false)) → (G (qs, (l, C))).2.eval y = !((qs.headD z).eval (C.eval (List.ofFn fun j : Fin l => Nat.testBit ((b₁).foldr (fun bit acc => 2 * acc + if bit = true then 1 else 0) 0) j) :: C.eval (List.ofFn fun j : Fin l => Nat.testBit ((b₂).foldr (fun bit acc => 2 * acc + if bit = true then 1 else 0) 0) j) :: C.eval (List.ofFn fun j : Fin l => Nat.testBit ((b₃).foldr (fun bit acc => 2 * acc + if bit = true then 1 else 0) 0) j) :: y))

/-- Hub statement `14fff5525150`, verbatim. -/
def HubNorm : Prop :=
  open PEqualNP.Library PEqualNP.CircuitLowerBounds in let E : ℕ × Circuit → List Bool := fun a => encodeNat a.1 ++ encodeList (fun g : Gate => encodeNat (GateOp.casesOn (motive := fun _ => ℕ) g.op 0 1 2 (fun q => q + 4) 3) ++ encodeList encodeNat g.inputs) a.2.gates ++ encodeNat a.2.output; (∀ m c₁ k : ℕ, ∃ c₂ : ℕ, ∀ (n l : ℕ) (C : Circuit), l ≤ n ^ k + k → (∀ g ∈ C.gates, (g.op ≠ GateOp.maj ∧ ∀ q : ℕ, g.op = GateOp.mod q → q = m) ∧ g.inputs.length ≤ n ^ c₁ + c₁) → C.size ≤ n ^ c₁ + c₁ → ∃ C' : Circuit, (∀ g ∈ C'.gates, g.op ≠ GateOp.maj ∧ ∀ q : ℕ, g.op = GateOp.mod q → q = m) ∧ (∀ y : List Bool, y.length = l → C'.eval y = C.eval y) ∧ (E (l, C')).length ≤ n ^ c₂ + c₂) ∧ (∀ m : ℕ, ∃ dec : List Bool → ℕ × Circuit, ComputableInPolyTime (fun y : List Bool => y) E dec ∧ (∀ w : List Bool, (∀ g ∈ (dec w).2.gates, g.op ≠ GateOp.maj ∧ ∀ q : ℕ, g.op = GateOp.mod q → q = m)) ∧ ∀ (l : ℕ) (C : Circuit), (∀ g ∈ C.gates, g.op ≠ GateOp.maj ∧ ∀ q : ℕ, g.op = GateOp.mod q → q = m) → dec (E (l, C)) = (l, C)) ∧ ((∀ {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ) (f : α → β) (g : β → γ), ComputableInPolyTime ea eb f → ComputableInPolyTime eb ec g → ComputableInPolyTime ea ec (fun a => g (f a))) ∧ (∀ {β γ : Type} (eb : β → List Bool) (ec : γ → List Bool) (f : List Bool × List Bool → β) (g : List Bool × List Bool → γ), ComputableInPolyTime encodePair eb f → ComputableInPolyTime encodePair ec g → ComputableInPolyTime encodePair (fun p : β × γ => eb p.1 ++ ec p.2) (fun a => (f a, g a))) ∧ ComputableInPolyTime encodePair (fun y : List Bool => y) (fun p : List Bool × List Bool => p.1) ∧ ComputableInPolyTime encodePair (fun y : List Bool => y) (fun p : List Bool × List Bool => p.2))

theorem ew_clean (h : HubEWv) : HubEW := h
theorem hier_clean (h : HubHierV) : HubHier := h

end SP110


namespace SP110

open PEqualNP.Library PEqualNP.CircuitLowerBounds

def dv (b : List Bool) : ℕ := b.foldr (fun t a => 2 * a + if t = true then 1 else 0) 0

def bitsF (l v : ℕ) : List Bool := List.ofFn fun j : Fin l => Nat.testBit v j

def z0 : Circuit := ⟨[], 0⟩

def E1 (C : Circuit) : List Bool := E (0, C)

def NoMaj (m : ℕ) (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ≠ GateOp.maj ∧ ∀ q : ℕ, g.op = GateOp.mod q → q = m

/-- The local-check relation: `p.2` is a table of length `2 ^ N` passing every check. -/
def Rt (c₀ : ℕ) (u v w : List Bool × List Bool → List Bool) (h : List Bool × List Bool → Bool) :
    Set (List Bool × List Bool) :=
  {p | p.2.length = 2 ^ NN c₀ p.1.length ∧ ∀ i : List Bool, i.length = NN c₀ p.1.length →
    h (p.1, p.2.getD (dv (u (p.1, i))) false :: p.2.getD (dv (v (p.1, i))) false ::
      p.2.getD (dv (w (p.1, i))) false :: i) = true}

def TabClean : Prop :=
  (∀ (L : Language Bool) (R : Set (List Bool × List Bool)) (b : ℕ),
    DecidableInTime encodePair R (fun m => (m + 1) * (Nat.log 2 (m + 2) + 1) ^ b + b) →
    (∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length = 2 ^ x.length ∧ (x, w) ∈ R) →
    ∃ (c₀ : ℕ) (u v w : List Bool × List Bool → List Bool) (h : List Bool × List Bool → Bool),
      ComputableInPolyTime encodePair (fun y : List Bool => y) u ∧
      ComputableInPolyTime encodePair (fun y : List Bool => y) v ∧
      ComputableInPolyTime encodePair (fun y : List Bool => y) w ∧
      ComputableInPolyTime encodePair Computability.encodeBool h ∧
      (∀ x i : List Bool, i.length = NN c₀ x.length →
        (u (x, i)).length = NN c₀ x.length ∧ (v (x, i)).length = NN c₀ x.length ∧
          (w (x, i)).length = NN c₀ x.length) ∧
      ∀ x : List Bool, x ∈ L ↔ ∃ tab : List Bool, (x, tab) ∈ Rt c₀ u v w h) ∧
  ((∀ c₀ : ℕ, ∃ k : ℕ, ∀ n : ℕ, 2 ^ NN c₀ n ≤ 2 ^ (n ^ k) + k) ∧
   (∀ a b g : ℕ, ∃ c : ℕ, (∀ n : ℕ, n ^ b + b ≤ n ^ c + c) ∧
      ∀ n N : ℕ, n ≤ N → ((n ^ a + a) + (n ^ b + b)) ^ g + g ≤ N ^ c + c))

def QClean : Prop :=
  ∀ (c0 : ℕ) (u v w : List Bool × List Bool → List Bool) (h : List Bool × List Bool → Bool),
    ComputableInPolyTime encodePair (fun y : List Bool => y) u →
    ComputableInPolyTime encodePair (fun y : List Bool => y) v →
    ComputableInPolyTime encodePair (fun y : List Bool => y) w →
    ComputableInPolyTime encodePair Computability.encodeBool h →
    (∀ x i : List Bool, i.length = NN c0 x.length →
      (u (x, i)).length = NN c0 x.length ∧ (v (x, i)).length = NN c0 x.length ∧
        (w (x, i)).length = NN c0 x.length) →
    DecidableInPolyTime encodePair (Rt c0 u v w h) ∧
    ∃ (Q : List Bool → List Circuit) (c : ℕ),
      ComputableInPolyTime (fun y : List Bool => y) (encodeList E1) Q ∧
      ∀ x : List Bool, (Q x).length = 1 + 3 * NN c0 x.length ∧ (∀ q ∈ Q x, Fanin2 q) ∧
        (encodeList E1 (Q x)).length ≤ x.length ^ c + c ∧
        ∀ i : List Bool, i.length = NN c0 x.length →
          (∀ t1 t2 t3 : Bool,
            ((Q x).headD z0).eval (t1 :: t2 :: t3 :: i) = h (x, t1 :: t2 :: t3 :: i)) ∧
          ∀ k : ℕ, k < NN c0 x.length →
            ((Q x).getD (1 + k) z0).eval i = (u (x, i)).getD k false ∧
            ((Q x).getD (1 + NN c0 x.length + k) z0).eval i = (v (x, i)).getD k false ∧
            ((Q x).getD (1 + 2 * NN c0 x.length + k) z0).eval i = (w (x, i)).getD k false

def GClean : Prop :=
  ∀ m : ℕ, ∃ (G : List Circuit × (ℕ × Circuit) → ℕ × Circuit) (c : ℕ),
    ComputableInPolyTime (fun p : List Circuit × (ℕ × Circuit) => encodeList E1 p.1 ++ E p.2) E G ∧
    ∀ (N : ℕ) (qs : List Circuit) (l : ℕ) (C : Circuit), qs.length = 1 + 3 * N →
      (∀ q ∈ qs, Fanin2 q) → NoMaj m C →
      (G (qs, (l, C))).1 = N ∧ Fanin2 (G (qs, (l, C))).2 ∧
      (E (G (qs, (l, C)))).length ≤ ((encodeList E1 qs).length + (E (l, C)).length) ^ c + c ∧
      ∀ y b₁ b₂ b₃ : List Bool, y.length = N → b₁.length = N → b₂.length = N → b₃.length = N →
        (∀ k : ℕ, k < N → ((qs.getD (1 + k) z0).eval y = b₁.getD k false ∧
          (qs.getD (1 + N + k) z0).eval y = b₂.getD k false ∧
          (qs.getD (1 + 2 * N + k) z0).eval y = b₃.getD k false)) →
        (G (qs, (l, C))).2.eval y = !((qs.headD z0).eval (C.eval (bitsF l (dv b₁)) ::
          C.eval (bitsF l (dv b₂)) :: C.eval (bitsF l (dv b₃)) :: y))

def NormClean : Prop :=
  (∀ m c₁ k : ℕ, ∃ c₂ : ℕ, ∀ (n l : ℕ) (C : Circuit), l ≤ n ^ k + k →
    (∀ g ∈ C.gates, (g.op ≠ GateOp.maj ∧ ∀ q : ℕ, g.op = GateOp.mod q → q = m) ∧
      g.inputs.length ≤ n ^ c₁ + c₁) → C.size ≤ n ^ c₁ + c₁ →
    ∃ C' : Circuit, NoMaj m C' ∧ (∀ y : List Bool, y.length = l → C'.eval y = C.eval y) ∧
      (E (l, C')).length ≤ n ^ c₂ + c₂) ∧
  (∀ m : ℕ, ∃ dec : List Bool → ℕ × Circuit,
    ComputableInPolyTime (fun y : List Bool => y) E dec ∧ (∀ w : List Bool, NoMaj m (dec w).2) ∧
-- github.com/jkivilin/pequalnp-related-findings · williams-transfer/WilliamsTransfer.lean · wm__gh_jkivilin_8370a4d1_1
    ∀ (l : ℕ) (C : Circuit), NoMaj m C → dec (E (l, C)) = (l, C)) ∧
  ((∀ {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (ec : γ → List γΓ)
      (f : α → β) (g : β → γ), ComputableInPolyTime ea eb f → ComputableInPolyTime eb ec g →
      ComputableInPolyTime ea ec (fun a => g (f a))) ∧
   (∀ {β γ : Type} (eb : β → List Bool) (ec : γ → List Bool) (f : List Bool × List Bool → β)
      (g : List Bool × List Bool → γ), ComputableInPolyTime encodePair eb f →
      ComputableInPolyTime encodePair ec g →
      ComputableInPolyTime encodePair (fun p : β × γ => eb p.1 ++ ec p.2) (fun a => (f a, g a))) ∧
   ComputableInPolyTime encodePair (fun y : List Bool => y)
     (fun p : List Bool × List Bool => p.1) ∧
   ComputableInPolyTime encodePair (fun y : List Bool => y)
     (fun p : List Bool × List Bool => p.2))

/-- The hub statements are definitionally the clean forms. -/
theorem tab_clean (h : HubTab) : TabClean := h
theorem q_clean (h : HubQ) : QClean := h
theorem g_clean (h : HubG) : GClean := h
theorem norm_clean (h : HubNorm) : NormClean := h

end SP110


namespace SP110

open PEqualNP.Library PEqualNP.CircuitLowerBounds

theorem dv_lt : ∀ b : List Bool, dv b < 2 ^ b.length := by
  intro b
  induction b with
  | nil => simp [dv]
  | cons t b ih =>
    have h : dv (t :: b) = 2 * dv b + if t = true then 1 else 0 := rfl
    rw [h, List.length_cons, pow_succ]
    split <;> omega

theorem exists_ofFn (i : List Bool) (N : ℕ) (h : i.length = N) :
    ∃ y : Fin N → Bool, List.ofFn y = i := by
  subst h
  exact ⟨i.get, List.ofFn_get i⟩

theorem range_map_eq (m v : ℕ) :
    (List.range m).map (fun b => Nat.testBit v b) = bitsF m v := by
  apply List.ext_getElem
  · simp [bitsF]
  · intro n h1 h2
    simp [bitsF]

theorem getD_ofFn {l : ℕ} (f : Fin l → Bool) (v : ℕ) (hv : v < l) :
    (List.ofFn f).getD v false = f ⟨v, hv⟩ := by
  simp [List.getD, hv]

theorem basic_noMaj (m : ℕ) (op : GateOp)
    (h : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    op ≠ GateOp.maj ∧ ∀ q : ℕ, op = GateOp.mod q → q = m := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h <;> subst h <;> exact ⟨by simp, fun q hq => by cases hq⟩

theorem zpow_le (d : ℕ) : (0 : ℕ) ^ d ≤ 1 := by
  cases d <;> simp

theorem pow_add_le (K1 K2 n : ℕ) : n ^ K1 + K1 + (n ^ K2 + K2) ≤ n ^ (K1 + K2 + 2) + (K1 + K2 + 2) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : n = 0 ∨ n = 1 := by omega
    rcases h0 with rfl | rfl
    · have a1 := zpow_le K1
      have a2 := zpow_le K2
      rw [show (0 : ℕ) ^ (K1 + K2 + 2) = 0 from by simp]
      generalize (0 : ℕ) ^ K1 = A at a1 ⊢
      generalize (0 : ℕ) ^ K2 = B at a2 ⊢
      omega
    · simp
      omega
  · have e1 : n ^ K1 ≤ n ^ (K1 + K2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : n ^ K2 ≤ n ^ (K1 + K2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : n ^ (K1 + K2 + 2) = n ^ (K1 + K2) * (n * n) := by ring
    have e4 : 2 * n ^ (K1 + K2) ≤ n ^ (K1 + K2) * (n * n) := by
      have : 2 ≤ n * n := by nlinarith
      nlinarith [Nat.zero_le (n ^ (K1 + K2))]
    omega

/-- Every polynomial over `ℕ` is below `n ^ K + K` for some `K ≥ 2`. -/
theorem poly_bound (p : Polynomial ℕ) : ∃ K : ℕ, 2 ≤ K ∧ ∀ n : ℕ, p.eval n ≤ n ^ K + K := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨K1, -, h1⟩ := hp
    obtain ⟨K2, -, h2⟩ := hq
    refine ⟨K1 + K2 + 2, by omega, fun n => ?_⟩
    rw [Polynomial.eval_add]
    exact (Nat.add_le_add (h1 n) (h2 n)).trans (pow_add_le K1 K2 n)
  | monomial d a =>
    refine ⟨d + a + 2, by omega, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have h0 : n = 0 ∨ n = 1 := by omega
      rcases h0 with rfl | rfl
      · have : (0 : ℕ) ^ d ≤ 1 := by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp
          · simp [Nat.pos_iff_ne_zero.mp hd]
        calc a * 0 ^ d ≤ a * 1 := Nat.mul_le_mul_left _ this
          _ ≤ 0 ^ (d + a + 2) + (d + a + 2) := by
            rw [show (0 : ℕ) ^ (d + a + 2) = 0 from by simp]; omega
      · simp
        omega
    · have e1 : a < 2 ^ a := Nat.lt_two_pow_self
      have e2 : 2 ^ a ≤ n ^ a := Nat.pow_le_pow_left hn a
      have e3 : n ^ (d + a + 2) = n ^ d * n ^ a * (n * n) := by ring
      have e4 : 1 ≤ n * n := by nlinarith
      have e5 : a * n ^ d ≤ n ^ d * n ^ a := by nlinarith [Nat.zero_le (n ^ d)]
      have e6 : n ^ d * n ^ a ≤ n ^ d * n ^ a * (n * n) := Nat.le_mul_of_pos_right _ (by omega)
      omega

end SP110


namespace SP110

open PEqualNP.Library PEqualNP.CircuitLowerBounds

theorem no_sat_cast {ev : List Bool → Bool} {N : ℕ} : ∀ n' : ℕ, n' = N →
    (¬ ∃ y : Fin n' → Bool, ev (List.ofFn y) = true) → ∀ y : Fin N → Bool, ev (List.ofFn y) ≠ true := by
  rintro n' rfl h y hy
  exact h ⟨y, hy⟩

/-- The reduction step for unrestricted circuits, from the four class-agnostic hub statements. -/
theorem reduce_clean (hT : TabClean) (hQ : QClean) (hG : GClean) (hN : NormClean) : Reduce := by
  intro L R b hR hL
  obtain ⟨hT1, hA1, -⟩ := hT
  obtain ⟨c₀, u, v, w, h, hu, hv, hw, hh, hlen, hLt⟩ := hT1 L R b hR hL
  refine ⟨c₀, fun hEW => ?_⟩
  obtain ⟨hRt, Q, cq, hQc, hQs⟩ := hQ c₀ u v w h hu hv hw hh hlen
  obtain ⟨G, cG, hGc, hGs⟩ := hG 0
  obtain ⟨hNorm, hDec, hComp, hPair, hFst, hSnd⟩ := hN
  obtain ⟨dec, hdecC, hdecG, hdecE⟩ := hDec 0
  obtain ⟨kE, hkE⟩ := hA1 c₀
  obtain ⟨p, hp⟩ := hEW (Rt c₀ u v w h) kE hRt
  obtain ⟨K, hK2, hK⟩ := poly_bound p
  obtain ⟨c₂, hc₂⟩ := hNorm 0 K K
  have hcomp : ComputableInPolyTime encodePair E
      (fun pw : List Bool × List Bool => G (Q pw.1, dec pw.2)) := by
    have h1 : ComputableInPolyTime encodePair (encodeList E1)
        (fun pw : List Bool × List Bool => Q pw.1) :=
      hComp encodePair (fun y : List Bool => y) (encodeList E1)
        (fun pw : List Bool × List Bool => pw.1) Q hFst hQc
    have h2 : ComputableInPolyTime encodePair E (fun pw : List Bool × List Bool => dec pw.2) :=
      hComp encodePair (fun y : List Bool => y) E
        (fun pw : List Bool × List Bool => pw.2) dec hSnd hdecC
    have h3 := hPair (encodeList E1) E _ _ h1 h2
    exact hComp encodePair _ E _ G h3 hGc
  have hev : ∀ (x : List Bool) (l : ℕ) (C : Circuit), NoMaj 0 C → ∀ i : List Bool,
      i.length = NN c₀ x.length →
      (G (Q x, (l, C))).2.eval i = !(h (x, C.eval (bitsF l (dv (u (x, i)))) ::
        C.eval (bitsF l (dv (v (x, i)))) :: C.eval (bitsF l (dv (w (x, i)))) :: i)) := by
    intro x l C hC i hi
    obtain ⟨hq1, hq2, -, hq4⟩ := hQs x
    obtain ⟨hb1, hb2, hb3⟩ := hlen x i hi
    obtain ⟨hq0, hqk⟩ := hq4 i hi
    obtain ⟨-, -, -, hG4⟩ := hGs (NN c₀ x.length) (Q x) l C hq1 hq2 hC
    rw [hG4 i _ _ _ hi hb1 hb2 hb3 hqk, hq0]
  refine ⟨c₂, fun pw => G (Q pw.1, dec pw.2), hcomp, ?_, ?_, ?_⟩
  · intro x wd
    obtain ⟨hq1, hq2, -, -⟩ := hQs x
    obtain ⟨hG1, hG2, -, -⟩ := hGs (NN c₀ x.length) (Q x) (dec wd).1 (dec wd).2 hq1 hq2 (hdecG wd)
    exact ⟨hG1, hG2⟩
  · intro x wd hun
    obtain ⟨hq1, hq2, -, -⟩ := hQs x
    obtain ⟨hG1, -, -, -⟩ := hGs (NN c₀ x.length) (Q x) (dec wd).1 (dec wd).2 hq1 hq2 (hdecG wd)
    have h1' : (G (Q x, dec wd)).1 = NN c₀ x.length := hG1
    have hun' : ¬ ∃ y : Fin (G (Q x, dec wd)).1 → Bool,
        (G (Q x, dec wd)).2.eval (List.ofFn y) = true := hun
    have hno := no_sat_cast (ev := (G (Q x, dec wd)).2.eval) _ h1' hun'
    refine (hLt x).mpr ⟨List.ofFn (fun vv : Fin (2 ^ NN c₀ x.length) =>
      (dec wd).2.eval (bitsF (dec wd).1 vv.val)), ?_⟩
    refine ⟨List.length_ofFn, fun i hi => ?_⟩
    obtain ⟨y, rfl⟩ := exists_ofFn i _ hi
    have hev' : (G (Q x, dec wd)).2.eval (List.ofFn y) =
        !(h (x, (dec wd).2.eval (bitsF (dec wd).1 (dv (u (x, List.ofFn y)))) ::
          (dec wd).2.eval (bitsF (dec wd).1 (dv (v (x, List.ofFn y)))) ::
          (dec wd).2.eval (bitsF (dec wd).1 (dv (w (x, List.ofFn y)))) :: List.ofFn y)) :=
      hev x (dec wd).1 (dec wd).2 (hdecG wd) _ hi
    have hY := hno y
    rw [hev'] at hY
    have hX : h (x, (dec wd).2.eval (bitsF (dec wd).1 (dv (u (x, List.ofFn y)))) ::
          (dec wd).2.eval (bitsF (dec wd).1 (dv (v (x, List.ofFn y)))) ::
          (dec wd).2.eval (bitsF (dec wd).1 (dv (w (x, List.ofFn y)))) :: List.ofFn y) = true := by
      simpa using hY
    obtain ⟨hb1, hb2, hb3⟩ := hlen x _ hi
    have e : ∀ bb : List Bool, bb.length = NN c₀ x.length →
        (List.ofFn (fun vv : Fin (2 ^ NN c₀ x.length) =>
          (dec wd).2.eval (bitsF (dec wd).1 vv.val))).getD (dv bb) false =
          (dec wd).2.eval (bitsF (dec wd).1 (dv bb)) := by
      intro bb hb
      have hlt : dv bb < 2 ^ NN c₀ x.length := by rw [← hb]; exact dv_lt bb
      rw [getD_ofFn _ _ hlt]
    show h (x, _ :: _ :: _ :: List.ofFn y) = true
    rw [e _ hb1, e _ hb2, e _ hb3]
    exact hX
  · intro x hx
    obtain ⟨tab, htab⟩ := (hLt x).mp hx
    have htl : tab.length = 2 ^ NN c₀ x.length := htab.1
    obtain ⟨m, l, C, hm, hl, hCs, hCg, hW⟩ := hp x ⟨tab, (le_of_eq htl).trans (hkE x.length), htab⟩
    obtain ⟨hWl, hWc⟩ := hW
    have hl2 : l = 2 ^ NN c₀ x.length := (List.length_ofFn).symm.trans hWl
    obtain ⟨C', hC'g, hC'e, hC'l⟩ := hc₂ x.length m C (hm.trans (hK _))
      (fun g hg => ⟨basic_noMaj 0 g.op (hCg g hg).1,
        (hCg g hg).2.trans (hK2.trans (Nat.le_add_left _ _))⟩)
      (hCs.trans (hK _))
    refine ⟨E (m, C'), hC'l, ?_⟩
    have key : ∀ a : ℕ × Circuit, a = G (Q x, (m, C')) →
        ¬ ∃ y : Fin a.1 → Bool, a.2.eval (List.ofFn y) = true := by
      rintro a rfl
      obtain ⟨hq1, hq2, -, -⟩ := hQs x
      obtain ⟨hG1, -, -, -⟩ := hGs (NN c₀ x.length) (Q x) m C' hq1 hq2 hC'g
      have hno : ∀ y : Fin (NN c₀ x.length) → Bool,
          (G (Q x, (m, C'))).2.eval (List.ofFn y) ≠ true := by
        intro y hy
        have hi : (List.ofFn y).length = NN c₀ x.length := List.length_ofFn
        rw [hev x m C' hC'g _ hi] at hy
        have hchk := hWc (List.ofFn y) hi
        have e : ∀ bb : List Bool, bb.length = NN c₀ x.length →
            (List.ofFn (fun i : Fin l =>
              C.eval ((List.range m).map (fun t => Nat.testBit i.val t)))).getD (dv bb) false =
              C'.eval (bitsF m (dv bb)) := by
          intro bb hb
          have hlt : dv bb < l := by rw [hl2, ← hb]; exact dv_lt bb
          rw [getD_ofFn _ _ hlt, hC'e _ (by simp [bitsF])]
          show C.eval ((List.range m).map (fun t => Nat.testBit (dv bb) t)) =
            C.eval (bitsF m (dv bb))
          rw [range_map_eq]
        obtain ⟨hb1, hb2, hb3⟩ := hlen x _ hi
        have hX : h (x, C'.eval (bitsF m (dv (u (x, List.ofFn y)))) ::
            C'.eval (bitsF m (dv (v (x, List.ofFn y)))) ::
            C'.eval (bitsF m (dv (w (x, List.ofFn y)))) :: List.ofFn y) = true := by
          rw [← e _ hb1, ← e _ hb2, ← e _ hb3]
          exact hchk
        rw [hX] at hy
        simp at hy
      intro hex
      exact hex.elim (fun y hy => by
        revert y
        rw [hG1]
        intro y hy
        exact hno y hy)
    exact key _ (by show G (Q x, dec (E (m, C'))) = _; rw [hdecE m C' hC'g])

end SP110


namespace SP110

-- github.com/jkivilin/pequalnp-related-findings · williams-transfer/WilliamsTransfer.lean · wm__gh_jkivilin_8370a4d1_2
/-- The reduction step from the hub statements as they stand. -/
theorem reduce_of_hub (hT : HubTab) (hQ : HubQ) (hG : HubG) (hN : HubNorm) : Reduce :=
  reduce_clean (tab_clean hT) (q_clean hQ) (g_clean hG) (norm_clean hN)

/-- **The transfer for unrestricted circuits, modulo the speed-up step.** The first six premises
are statements of the hub's Williams tree, verbatim; `Speed` is the one step with no hub
counterpart. -/
theorem transfer_of_hub (hEW : HubEWv) (hHier : HubHierV) (hT : HubTab) (hQ : HubQ) (hG : HubG)
    (hN : HubNorm) (hSpeed : Speed) : Transfer :=
  transfer_of_steps (ew_clean hEW) (hier_clean hHier) (reduce_of_hub hT hQ hG hN) hSpeed

theorem transferAll_of_hub (hEW : HubEWv) (hHier : HubHierV) (hT : HubTab) (hQ : HubQ) (hG : HubG)
    (hN : HubNorm) (hSpeed : Speed) : TransferAll :=
  transferAll_of_transfer (transfer_of_hub hEW hHier hT hQ hG hN hSpeed)

/-- The statement of the conditional theorem, spelled out. -/
example : Transfer = (∃ k : ℕ, SatSpeedup k →
    ¬ (PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly)) := rfl

end SP110



namespace SP110

open PEqualNP.Library PEqualNP.CircuitLowerBounds

/-- The output of a polynomial-time function of a pair is polynomially long. -/
def OutLen : Prop :=
  ∀ {β : Type} (eb : β → List Bool) (F : List Bool × List Bool → β),
    ComputableInPolyTime encodePair eb F →
    ∃ q : Polynomial ℕ, ∀ z : List Bool × List Bool,
      (eb (F z)).length ≤ q.eval (z.1.length + z.2.length)

/-- Run a decider after a polynomial-time function, behind a length guard on the second
component, and negate: the cost is the decider's cost on `F z` plus a polynomial. -/
def Guarded : Prop :=
  ∀ {β : Type} (eb : β → List Bool) (F : List Bool × List Bool → β) (S : Set β) (T : β → ℕ)
    (p : Polynomial ℕ), ComputableInPolyTime encodePair eb F → DecidableWithin eb S T →
    ∃ q : Polynomial ℕ,
      DecidableWithin (fun z : List Bool × List Bool => encodeList (fun bit => [bit]) z.1 ++ z.2)
        {z | z.2.length ≤ p.eval z.1.length ∧ F z ∉ S}
        (fun z => T (F z) + q.eval (z.1.length + z.2.length))

theorem decWithin_mono {α : Type} {ea : α → List Bool} {S : Set α} {T T' : α → ℕ}
    (h : DecidableWithin ea S T) (hT : ∀ a, T a ≤ T' a) : DecidableWithin ea S T' := by
  obtain ⟨f, c, hf, hc⟩ := h
  refine ⟨f, c, hf, fun a => ?_⟩
  obtain ⟨o⟩ := hc a
  exact ⟨⟨o.toEvalsTo, o.steps_le_m.trans (hT a)⟩⟩

theorem div_le_div' (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  rw [Nat.le_div_iff_mul_le hd]
  have h1 : a / b * b ≤ a := Nat.div_mul_le_self a b
  have h2 : a / b * d * b ≤ c * b := by
    calc a / b * d * b = a / b * b * d := by ring
      _ ≤ a * d := Nat.mul_le_mul_right d h1
      _ ≤ c * b := h
  exact Nat.le_of_mul_le_mul_right h2 hb

theorem NN_mono (e : ℕ) {n n' : ℕ} (h : n ≤ n') : NN e n ≤ NN e n' := by
  unfold NN
  exact Nat.add_le_add h (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1))

theorem two_pow_NN (e n : ℕ) : 2 ^ NN e n ≤ 2 ^ n * (2 * (n + 2)) ^ e := by
  unfold NN
  rw [pow_add, pow_mul']
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ e)
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

/-- The saving `n ^ (e + 3)` on `NN e n` inputs beats `2 ^ n / (n + 1) ^ 2`, up to a constant. -/
theorem fast_bound (e : ℕ) : ∃ D : ℕ, ∀ n : ℕ,
    2 ^ NN e n / NN e n ^ (e + 3) ≤ 2 ^ n / (n + 1) ^ 2 + D := by
  refine ⟨2 ^ NN e (4 ^ (e + 1)), fun n => ?_⟩
  by_cases hn : 4 ^ (e + 1) ≤ n
  · refine le_trans ?_ (Nat.le_add_right _ _)
    have h4 : 4 ≤ n := le_trans (by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) hn
    have hN : n ≤ NN e n := Nat.le_add_right _ _
    have hNpos : 0 < NN e n ^ (e + 3) := Nat.pow_pos (by omega)
    apply div_le_div' _ _ _ _ hNpos (by positivity)
    have a1 : 2 * (n + 2) ≤ 4 * n := by omega
    have a2 : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
    have a3 : (2 * (n + 2)) ^ e ≤ 4 ^ e * n ^ e := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left a1 e
    have a4 : (2 * (n + 2)) ^ e * (n + 1) ^ 2 ≤ n ^ (e + 3) := by
      calc (2 * (n + 2)) ^ e * (n + 1) ^ 2 ≤ (4 ^ e * n ^ e) * (4 * n ^ 2) := Nat.mul_le_mul a3 a2
        _ = 4 ^ (e + 1) * n ^ (e + 2) := by ring
        _ ≤ n * n ^ (e + 2) := Nat.mul_le_mul_right _ hn
        _ = n ^ (e + 3) := by ring
    calc 2 ^ NN e n * (n + 1) ^ 2 ≤ 2 ^ n * (2 * (n + 2)) ^ e * (n + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (two_pow_NN e n)
      _ = 2 ^ n * ((2 * (n + 2)) ^ e * (n + 1) ^ 2) := by ring
      _ ≤ 2 ^ n * n ^ (e + 3) := Nat.mul_le_mul_left _ a4
      _ ≤ 2 ^ n * NN e n ^ (e + 3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)
  · have hn' : n ≤ 4 ^ (e + 1) := by omega
    calc 2 ^ NN e n / NN e n ^ (e + 3) ≤ 2 ^ NN e n := Nat.div_le_self _ _
      _ ≤ 2 ^ NN e (4 ^ (e + 1)) := Nat.pow_le_pow_right (by norm_num) (NN_mono e hn')
      _ ≤ _ := Nat.le_add_left _ _

end SP110


namespace SP110

open PEqualNP.Library PEqualNP.CircuitLowerBounds

theorem witness_bound_le (cw K n : ℕ) : n ^ cw + cw ≤ n ^ (K + cw + 1) + (K + cw + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := zpow_le cw
    rw [show (0 : ℕ) ^ (K + cw + 1) = 0 from by simp]
    generalize (0 : ℕ) ^ cw = A at this ⊢
    omega
  · have : n ^ cw ≤ n ^ (K + cw + 1) := Nat.pow_le_pow_right hn (by omega)
    omega

/-- **The speed-up step, from the two machine statements.** -/
theorem speed_of_machine (hOut : OutLen) (hGd : Guarded) : Speed := by
  intro e hH L ⟨cw, F, hF, huniv, hsound, hcompl⟩
  obtain ⟨ql, hql⟩ := hOut E F hF
  obtain ⟨Kl, -, hKl⟩ := poly_bound ql
  obtain ⟨c, -, hc⟩ := poly_bound
    ((Polynomial.X + Polynomial.X ^ cw + Polynomial.C cw) ^ Kl + Polynomial.C Kl)
  have hc' : ∀ n : ℕ, (n + n ^ cw + cw) ^ Kl + Kl ≤ n ^ c + c := by
    intro n
    have := hc n
    simpa using this
  obtain ⟨K0, hS⟩ := hH c
  obtain ⟨q, hq⟩ := hGd E F _ _ (Polynomial.X ^ cw + Polynomial.C cw) hF hS
  obtain ⟨D, hD⟩ := fast_bound e
  obtain ⟨K', -, hK'⟩ := poly_bound
    (Polynomial.C D + Polynomial.C (2 ^ K0) * (ql + Polynomial.C 2) ^ K0 + q)
  have hK'' : ∀ m : ℕ, D + 2 ^ K0 * (ql.eval m + 2) ^ K0 + q.eval m ≤ m ^ K' + K' := by
    intro m
    have := hK' m
    simpa using this
  -- instances behind the guard are small
  have hsmall : ∀ x w : List Bool, w.length ≤ x.length ^ cw + cw →
      (E (F (x, w))).length ≤ (F (x, w)).1 ^ c + c := by
    intro x w hw
    rw [(huniv x w).1]
    calc (E (F (x, w))).length ≤ ql.eval (x.length + w.length) := hql (x, w)
      _ ≤ (x.length + w.length) ^ Kl + Kl := hKl _
      _ ≤ (x.length + x.length ^ cw + cw) ^ Kl + Kl :=
        Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) Kl) Kl
      _ ≤ x.length ^ c + c := hc' _
      _ ≤ NN e x.length ^ c + c :=
        Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_add_right _ _) c) c
  refine ⟨K' + cw + 1, _, decWithin_mono hq (fun z => ?_), fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · -- the time bound
    obtain ⟨x, w⟩ := z
    have hT : (if K0 ≤ (F (x, w)).1 ∧ (E (F (x, w))).length ≤ (F (x, w)).1 ^ c + c
        then 2 ^ (F (x, w)).1 / (F (x, w)).1 ^ (e + 3)
        else 2 ^ K0 * ((E (F (x, w))).length + 2) ^ K0) ≤
        2 ^ x.length / (x.length + 1) ^ 2 + D +
          2 ^ K0 * (ql.eval (x.length + w.length) + 2) ^ K0 := by
      split
      · rw [(huniv x w).1]
        exact (hD x.length).trans (Nat.le_add_right _ _)
      · refine le_trans ?_ (Nat.le_add_left _ _)
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (hql (x, w)) 2) K0)
    have h2 := hK'' (x.length + w.length)
    have h3 : (x.length + w.length) ^ K' + K' ≤
        (x.length + w.length + 1) ^ (K' + cw + 1) + (K' + cw + 1) := by
      have a1 : (x.length + w.length) ^ K' ≤ (x.length + w.length + 1) ^ K' :=
        Nat.pow_le_pow_left (Nat.le_succ _) K'
      have a2 : (x.length + w.length + 1) ^ K' ≤ (x.length + w.length + 1) ^ (K' + cw + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    show (if K0 ≤ (F (x, w)).1 ∧ (E (F (x, w))).length ≤ (F (x, w)).1 ^ c + c
        then 2 ^ (F (x, w)).1 / (F (x, w)).1 ^ (e + 3)
        else 2 ^ K0 * ((E (F (x, w))).length + 2) ^ K0) + q.eval (x.length + w.length) ≤
      2 ^ x.length / (x.length + 1) ^ 2 + (x.length + w.length + 1) ^ (K' + cw + 1) +
        (K' + cw + 1)
    omega
  · obtain ⟨w, hw, hun⟩ := hcompl x hx
    refine ⟨w, hw.trans (witness_bound_le cw K' x.length), ?_, fun hS' => hun hS'.2.2⟩
    show w.length ≤ (Polynomial.X ^ cw + Polynomial.C cw).eval x.length
    simpa using hw
  · obtain ⟨w, -, hg, hns⟩ := hx
    have hg' : w.length ≤ x.length ^ cw + cw := by
      have : w.length ≤ (Polynomial.X ^ cw + Polynomial.C cw).eval x.length := hg
      simpa using this
    exact hsound x w (fun hsat => hns ⟨hsmall x w hg', (huniv x w).2, hsat⟩)

/-- The transfer from the hub statements and the two machine statements. -/
theorem transfer_of_hub_machine (hEW : HubEWv) (hHier : HubHierV) (hT : HubTab) (hQ : HubQ)
    (hG : HubG) (hN : HubNorm) (hOut : OutLen) (hGd : Guarded) : Transfer :=
  transfer_of_hub hEW hHier hT hQ hG hN (speed_of_machine hOut hGd)

end SP110



namespace SP110

open Turing PEqualNP.Library PEqualNP.Library.Machines PEqualNP.CircuitLowerBounds

theorem outLen : OutLen := by
  intro β eb F hF
  obtain ⟨c⟩ := hF
  refine ⟨Polynomial.X + Polynomial.C (maxPush c.tm) * c.time, fun z => ?_⟩
  obtain ⟨⟨steps, hev⟩, hle⟩ := c.outputsFun z
  have hev' : (flip bind (TM2.step c.tm.m))^[steps]
      (some (⟨some c.tm.main, c.tm.initialState, Function.update (fun _ => []) c.tm.k₀
        (List.map c.inputAlphabet.invFun (encodePair z))⟩ : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ)) =
      some (⟨none, c.tm.initialState, Function.update (fun _ => []) c.tm.k₁
        (List.map c.outputAlphabet.invFun (eb (F z)))⟩ : TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ) := by
    rw [← initList_eq, ← haltList_eq]; exact hev
  have key := run_length c.tm c.tm.k₁ steps _ _ hev'
  simp only [Function.update_self, List.length_map] at key
  have hin : ((Function.update (fun _ => ([] : List _)) c.tm.k₀
      (List.map c.inputAlphabet.invFun (encodePair z)) : ∀ k, List (c.tm.Γ k)) c.tm.k₁).length ≤
      (encodePair z).length := by
    by_cases hk : c.tm.k₁ = c.tm.k₀
    · rw [hk]; simp
    · rw [Function.update_of_ne hk]; simp
  have hl : (encodePair z).length = z.1.length + z.2.length := by simp [encodePair]
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hl] at hin hle
  calc (eb (F z)).length ≤ (z.1.length + z.2.length) + maxPush c.tm * steps := key.trans (by omega)
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _

/-- The transducer that turns `encodeList (fun bit => [bit]) x ++ w` into the tagged pair. -/
def dstep : Option Bool → Bool → Option Bool × Option (Bool ⊕ Bool)
  | some false, true => (some true, none)
  | some false, false => (none, none)
  | some true, b => (some false, some (Sum.inl b))
  | none, b => (none, some (Sum.inr b))

def dec2 : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: l => ([], l)
  | true :: [] => ([], [])
  | true :: b :: l => (b :: (dec2 l).1, (dec2 l).2)

theorem fstRun_tail : ∀ l : List Bool,
    fstRun dstep (fun _ => none) none l = l.map Sum.inr := by
  intro l
  induction l with
  | nil => simp [fstRun]
  | cons a l ih => simp [fstRun, dstep, ih]

theorem dec2_spec : ∀ s : List Bool,
    encodePair (dec2 s) = fstRun dstep (fun _ => none) (some false) s
-- github.com/jkivilin/pequalnp-related-findings · williams-transfer/WilliamsTransfer.lean · wm__gh_jkivilin_8370a4d1_3
  | [] => by simp [dec2, encodePair, fstRun]
  | false :: l => by simp [dec2, encodePair, fstRun, dstep, fstRun_tail]
  | true :: [] => by simp [dec2, encodePair, fstRun, dstep]
  | true :: b :: l => by
    have ih := dec2_spec l
    simp only [encodePair] at ih
    simp [dec2, encodePair, fstRun, dstep, ih]

theorem dec2_enc (x w : List Bool) : dec2 (encodeList (fun bit : Bool => [bit]) x ++ w) = (x, w) := by
  induction x with
  | nil => simp [encodeList, dec2]
  | cons b x ih =>
    have e : encodeList (fun bit : Bool => [bit]) (b :: x) ++ w =
        true :: b :: (encodeList (fun bit : Bool => [bit]) x ++ w) := by simp [encodeList]
    rw [e, dec2, ih]

theorem enc_len (x : List Bool) :
    (encodeList (fun bit : Bool => [bit]) x).length = 2 * x.length + 1 := by
  induction x with
  | nil => simp [encodeList]
  | cons b x ih =>
    simp only [encodeList, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem dec2_cpt : ComputableInPolyTime (fun s : List Bool => s) encodePair dec2 :=
  fst_polyTime _ _ dec2 dstep (fun _ => none) (some false) dec2_spec

theorem cpt_out_id {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (fun y : List βΓ => y) (fun a => eb (f a)) := by
  obtain ⟨c⟩ := h
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

theorem cpt_of_out_id {α β αΓ βΓ : Type} {ea : α → List αΓ} (eb : β → List βΓ) (f : α → β)
    (h : ComputableInPolyTime ea (fun y : List βΓ => y) (fun a => eb (f a))) :
    ComputableInPolyTime ea eb f := by
  obtain ⟨c⟩ := h
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

theorem guard_cpt (p : Polynomial ℕ) :
    ComputableInPolyTime (fun s : List Bool => s) (fun s : List Bool => s)
      (fun s => [decide ((dec2 s).2.length ≤ p.eval (dec2 s).1.length)]) := by
  have cT : ComputableInPolyTime encodePair Computability.encodeBool
      (fun _ : List Bool × List Bool => true) :=
by
    have h0 := cpt_comp cpt_fst (constList_polyTime [true])
    exact cpt_of_out_id Computability.encodeBool (fun _ => true) h0
  have h := cpt_out_id (cpt_comp dec2_cpt (nf_decider (fun _ => true) p cT))
  have e : (fun s : List Bool => [decide ((dec2 s).2.length ≤ p.eval (dec2 s).1.length)]) =
      (fun s : List Bool => Computability.encodeBool
        (decide ((dec2 s).2.length ≤ p.eval (dec2 s).1.length) && true)) := by
    funext s; simp [Computability.encodeBool]
  rw [e]; exact h

theorem fm_map_some {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

/-- The finishing function: on `([b], [g])` it answers `!b && g`. -/
def finC (q : List Bool × List Bool) : Bool := (q.1.map not ++ q.2).all id

theorem finC_cpt : ComputableInPolyTime encodePair Computability.encodeBool finC := by
  have hneg : ComputableInPolyTime encodePair encodePair
      (fun q : List Bool × List Bool => (q.1.map not, q.2)) := by
    refine filterMap_polyTime _ _ _
      (fun s : Bool ⊕ Bool => some (Sum.elim (fun b => Sum.inl (!b)) Sum.inr s)) ?_
    rintro ⟨x, w⟩
    simp only [encodePair, List.filterMap_append]
    rw [fm_map_some Sum.inl
        (fun s : Bool ⊕ Bool => some (Sum.elim (fun b => Sum.inl (!b)) Sum.inr s))
        (fun b => Sum.inl (!b)) (fun _ => rfl) x,
      fm_map_some Sum.inr
        (fun s : Bool ⊕ Bool => some (Sum.elim (fun b => Sum.inl (!b)) Sum.inr s))
        (fun b => Sum.inr b) (fun _ => rfl) w, List.map_map]
    rfl
  have h0 := cpt_comp hneg allTrue_polyTime
  exact h0

theorem poly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h d)

end SP110


namespace SP110

open Turing PEqualNP.Library PEqualNP.Library.Machines PEqualNP.CircuitLowerBounds

/-- Run the decider `cS` on the first component of a pair, keeping the second. -/
def chB (cS : TM2ComputableAux Bool Bool) : FinTM2 :=
  Gen.firstM cS.tm Bool cS.inputAlphabet.invFun cS.outputAlphabet

def ch1 (cA : TM2ComputableAux Bool (Bool ⊕ Bool)) (cS : TM2ComputableAux Bool Bool) : FinTM2 :=
  comp cA.tm (chB cS) (fun y => cA.outputAlphabet y) (some (Sum.inl true))

def ch2 (cA : TM2ComputableAux Bool (Bool ⊕ Bool)) (cS : TM2ComputableAux Bool Bool)
    (cC : TM2ComputableAux (Bool ⊕ Bool) Bool) : FinTM2 :=
  comp (ch1 cA cS) cC.tm (fun y => cC.inputAlphabet.invFun y)
    (some (cC.inputAlphabet.invFun (Sum.inl true)))

def chAux (cA : TM2ComputableAux Bool (Bool ⊕ Bool)) (cS : TM2ComputableAux Bool Bool)
    (cC : TM2ComputableAux (Bool ⊕ Bool) Bool) : TM2ComputableAux Bool Bool where
  tm := ch2 cA cS cC
  inputAlphabet := cA.inputAlphabet
  outputAlphabet := cC.outputAlphabet

/-- A polynomial-time function into pairs, then a decider on the first component, then a
polynomial-time finishing function: the run and its length. -/
theorem chain3 {fA : List Bool → List Bool × List Bool} {fC : List Bool × List Bool → Bool}
    (cA : TM2ComputableInPolyTime (fun s : List Bool => s) encodePair fA)
    (cS : TM2ComputableAux Bool Bool)
    (cC : TM2ComputableInPolyTime encodePair Computability.encodeBool fC)
    (s : List Bool) (b : Bool) (t : ℕ)
    (hS : Nonempty (TM2OutputsInTime cS.tm ((fA s).1.map cS.inputAlphabet.invFun)
      (some ((Computability.encodeBool b).map cS.outputAlphabet.invFun)) t)) :
    Nonempty (TM2OutputsInTime (chAux cA.toTM2ComputableAux cS cC.toTM2ComputableAux).tm
      (s.map (chAux cA.toTM2ComputableAux cS cC.toTM2ComputableAux).inputAlphabet.invFun)
      (some ((Computability.encodeBool (fC ([b], (fA s).2))).map
        (chAux cA.toTM2ComputableAux cS cC.toTM2ComputableAux).outputAlphabet.invFun))
      (t + cA.time.eval s.length + cC.time.eval (1 + (fA s).2.length) + 4 * (fA s).1.length +
        6 * (fA s).2.length + 20)) := by
  obtain ⟨rS⟩ := hS
  have rA := cA.outputsFun s
  have hA : (flip bind (TM2.step cA.tm.m))^[rA.steps]
      (some (initList cA.tm (s.map cA.inputAlphabet.invFun))) =
      some (haltList cA.tm ((encodePair (fA s)).map cA.outputAlphabet.invFun)) :=
    rA.evals_in_steps
  have hSr : (flip bind (TM2.step cS.tm.m))^[rS.steps]
      (some (initList cS.tm ((fA s).1.map cS.inputAlphabet.invFun))) =
      some (haltList cS.tm ((Computability.encodeBool b).map cS.outputAlphabet.invFun)) :=
    rS.evals_in_steps
  obtain ⟨nB, hnB, hB⟩ := Gen.first_run (C := Bool) cS.inputAlphabet.invFun cS.outputAlphabet
    (fA s).1 (fA s).2 _ rS.steps hSr
  have hm : ((Computability.encodeBool b).map cS.outputAlphabet.invFun).map cS.outputAlphabet =
      [b] := congrArg (fun y => [y]) (cS.outputAlphabet.right_inv b)
  rw [hm] at hB
  have hφ1 : ((encodePair (fA s)).map cA.outputAlphabet.invFun).map
      (fun y => cA.outputAlphabet y) = Gen.gpair ((fA s).1, (fA s).2) := by
    rw [List.map_map]
    have : ∀ l : List (Bool ⊕ Bool),
        l.map ((fun y => cA.outputAlphabet y) ∘ cA.outputAlphabet.invFun) = l := fun l => by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun y _ => cA.outputAlphabet.right_inv y
    rw [this]; rfl
  have hB' : (flip bind (TM2.step (chB cS).m))^[nB]
      (some (initList (chB cS) (((encodePair (fA s)).map cA.outputAlphabet.invFun).map
        (fun y => cA.outputAlphabet y)))) =
      some (haltList (chB cS) (Gen.gpair ([b], (fA s).2))) :=
    (congrArg (fun l => (flip bind (TM2.step (chB cS).m))^[nB] (some (initList (chB cS) l)))
      hφ1).trans hB
  obtain ⟨n1, hn1, -, h1⟩ := comp_run (M1 := cA.tm) (M2 := chB cS)
    (fun y => cA.outputAlphabet y) (some (Sum.inl true)) (fun h => by simp at h)
    _ _ _ rA.steps nB hA hB'
  have rC := cC.outputsFun ([b], (fA s).2)
  have hC : (flip bind (TM2.step cC.tm.m))^[rC.steps]
      (some (initList cC.tm ((Gen.gpair ([b], (fA s).2)).map
        (fun y => cC.inputAlphabet.invFun y)))) =
      some (haltList cC.tm ((Computability.encodeBool (fC ([b], (fA s).2))).map
        cC.outputAlphabet.invFun)) := rC.evals_in_steps
  obtain ⟨n2, hn2, -, h2⟩ := comp_run (M1 := ch1 cA.toTM2ComputableAux cS) (M2 := cC.tm)
    (fun y => cC.inputAlphabet.invFun y) (some (cC.inputAlphabet.invFun (Sum.inl true)))
    (fun h => by simp at h) _ _ _ n1 rC.steps h1 hC
  refine ⟨⟨⟨n2, h2⟩, ?_⟩⟩
  have bA : rA.steps ≤ cA.time.eval s.length := rA.steps_le_m
  have bS := rS.steps_le_m
  have hl : (encodePair ([b], (fA s).2)).length = 1 + (fA s).2.length := by
    simp [encodePair]; omega
  have hl2 : (encodePair (fA s)).length = (fA s).1.length + (fA s).2.length := by
    simp [encodePair]
  have hl3 : (Gen.gpair ([b], (fA s).2)).length = 1 + (fA s).2.length := by
    simp [Gen.gpair]; omega
  have bC : rC.steps ≤ cC.time.eval (1 + (fA s).2.length) :=
    rC.steps_le_m.trans (le_of_eq (congrArg (fun n => cC.time.eval n) hl))
  have hn1' : n1 ≤ rA.steps + (2 * ((fA s).1.length + (fA s).2.length) + 2) + nB := by
    rw [← hl2]
    have := hn1
    rwa [List.length_map] at this
  have hn2' : n2 ≤ n1 + (2 * (1 + (fA s).2.length) + 2) + rC.steps := by
    rw [← hl3]
    exact hn2
  have hnB' : nB ≤ rS.steps + 2 * (fA s).1.length + 2 * (fA s).2.length + 2 * 1 + 5 := by
    have := hnB
    rwa [List.length_map] at this
  have key : ∀ (sA sS sC nB n1 n2 x w tA tC : ℕ), sA ≤ tA → sS ≤ t → sC ≤ tC →
      nB ≤ sS + 2 * x + 2 * w + 2 * 1 + 5 → n1 ≤ sA + (2 * (x + w) + 2) + nB →
      n2 ≤ n1 + (2 * (1 + w) + 2) + sC → n2 ≤ t + tA + tC + 4 * x + 6 * w + 20 := by
    intros; omega
  exact key _ _ _ _ _ _ _ _ _ _ bA bS bC hnB' hn1' hn2'

end SP110


namespace SP110

open Turing PEqualNP.Library PEqualNP.Library.Machines PEqualNP.CircuitLowerBounds

def outputs_congr {tm : FinTM2} {l : List (tm.Γ tm.k₀)} {o o' : Option (List (tm.Γ tm.k₁))}
    {m m' : ℕ} (r : TM2OutputsInTime tm l o m) (ho : o = o') (hm : m ≤ m') :
    TM2OutputsInTime tm l o' m' := by
  subst ho
  exact ⟨r.toEvalsTo, r.steps_le_m.trans hm⟩

theorem finC_two (b g : Bool) : finC ([b], [g]) = (g && !b) := by
  cases b <;> cases g <;> rfl

/-- **The machine step.** -/
theorem guarded : Guarded := by
  intro β eb F S T p hF hS
  obtain ⟨fS, cS, hfS, hcS⟩ := hS
  obtain ⟨cA⟩ := cpt_pair (cpt_out_id (cpt_comp dec2_cpt hF)) (guard_cpt p)
  obtain ⟨cC⟩ := finC_cpt
  obtain ⟨ql, hql⟩ := outLen eb F hF
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℕ, ∀ m : ℕ,
      q.eval m = cA.time.eval (2 * m + 1) + cC.time.eval 2 + 4 * ql.eval m + 26 :=
    ⟨cA.time.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) +
      Polynomial.C (cC.time.eval 2) + Polynomial.C 4 * ql + Polynomial.C 26,
      fun m => by simp [Polynomial.eval_comp]⟩
  refine ⟨q, fun z => decide (z.2.length ≤ p.eval z.1.length) && !fS (F z),
    chAux cA.toTM2ComputableAux cS cC.toTM2ComputableAux, fun z => ?_, fun z => ?_⟩
  · show (z.2.length ≤ p.eval z.1.length ∧ F z ∉ S) ↔ _
    rw [hfS (F z)]
    simp
  · obtain ⟨x, w⟩ := z
    have hd : dec2 (encodeList (fun bit : Bool => [bit]) x ++ w) = (x, w) := dec2_enc x w
    have hpre : Nonempty (TM2OutputsInTime cS.tm
        ((eb (F (dec2 (encodeList (fun bit : Bool => [bit]) x ++ w)))).map cS.inputAlphabet.invFun)
        (some ((Computability.encodeBool (fS (F (x, w)))).map cS.outputAlphabet.invFun))
        (T (F (x, w)))) := by
      rw [hd]; exact hcS (F (x, w))
    obtain ⟨r⟩ := chain3 cA cS cC (encodeList (fun bit : Bool => [bit]) x ++ w) (fS (F (x, w)))
      (T (F (x, w))) hpre
    have e : finC ([fS (F (x, w))],
        [decide ((dec2 (encodeList (fun bit : Bool => [bit]) x ++ w)).2.length ≤
          p.eval (dec2 (encodeList (fun bit : Bool => [bit]) x ++ w)).1.length)]) =
        (decide (w.length ≤ p.eval x.length) && !fS (F (x, w))) := by
      rw [hd, finC_two]
    refine ⟨outputs_congr r (congrArg (fun v => some ((Computability.encodeBool v).map
      (chAux cA.toTM2ComputableAux cS cC.toTM2ComputableAux).outputAlphabet.invFun)) e) ?_⟩
    have hsl : (encodeList (fun bit : Bool => [bit]) x ++ w).length ≤
        2 * (x.length + w.length) + 1 := by
      rw [List.length_append, enc_len]; omega
    have h1 := poly_mono cA.time hsl
-- github.com/jkivilin/pequalnp-related-findings · williams-transfer/WilliamsTransfer.lean · wm__gh_jkivilin_8370a4d1_4
    have h2 : (eb (F (dec2 (encodeList (fun bit : Bool => [bit]) x ++ w)))).length ≤
        ql.eval (x.length + w.length) := by
      rw [hd]; exact hql (x, w)
    have h3 := hq (x.length + w.length)
    show T (F (x, w)) + cA.time.eval (encodeList (fun bit : Bool => [bit]) x ++ w).length +
        cC.time.eval 2 +
        4 * (eb (F (dec2 (encodeList (fun bit : Bool => [bit]) x ++ w)))).length + 6 * 1 + 20 ≤
      T (F (x, w)) + q.eval (x.length + w.length)
    omega

/-- **The speed-up step for unrestricted circuits.** -/
theorem speed : Speed := speed_of_machine outLen guarded

/-- **The transfer for unrestricted circuits**, from six statements of the hub's Williams tree
(verbatim) and nothing else: a satisfiability algorithm for fan-in-two circuits that saves a
fixed polynomial factor over `2 ^ n` implies `NEXP ⊄ P/poly`. -/
theorem transfer (hEW : HubEWv) (hHier : HubHierV) (hT : HubTab) (hQ : HubQ) (hG : HubG)
    (hN : HubNorm) : ∃ k : ℕ, SatSpeedup k →
      ¬ (PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly) :=
  transfer_of_hub hEW hHier hT hQ hG hN speed

theorem transferAll (hEW : HubEWv) (hHier : HubHierV) (hT : HubTab) (hQ : HubQ) (hG : HubG)
    (hN : HubNorm) : (∀ k : ℕ, SatSpeedup k) →
      ¬ (PEqualNP.Library.NEXP ⊆ PEqualNP.CircuitLowerBounds.PPoly) :=
  transferAll_of_transfer (transfer hEW hHier hT hQ hG hN)

end SP110

#print axioms SP110.outLen
#print axioms SP110.guarded
#print axioms SP110.speed
#print axioms SP110.transfer
#print axioms SP110.transferAll

-- End of williams-transfer/WilliamsTransfer.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_8370a4d1
