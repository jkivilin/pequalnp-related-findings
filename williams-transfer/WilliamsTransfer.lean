import Mathlib
import PEqualNP.Defs.Base
import PEqualNP.Defs.Classes
import PEqualNP.Defs.CircuitLowerBounds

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

/-- `L` reduces to unsatisfiability of fan-in-two circuits on `n + e * (log n + 1)` inputs,
with a short nondeterministic guess `w`. -/
def UnsatReduction (L : Language Bool) (e : ℕ) : Prop :=
  ∃ (c : ℕ) (F : List Bool × List Bool → ℕ × Circuit), ComputableInPolyTime encodePair E F ∧
    ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ x.length ^ c + c ∧
      let a := F (x, w)
      a.1 = x.length + e * (Nat.log 2 (x.length + 2) + 1) ∧ (E a).length ≤ a.1 ^ c + c ∧
        Fanin2 a.2 ∧ ¬ ∃ y : Fin a.1 → Bool, a.2.eval (List.ofFn y) = true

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

def NN (c₀ n : ℕ) : ℕ := n + c₀ * (Nat.log 2 (n + 2) + 1)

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
  obtain ⟨hT1, hA1, hA2⟩ := hT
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
  obtain ⟨c, hc1, hc2⟩ := hA2 cq c₂ cG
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
  refine ⟨c, fun pw => G (Q pw.1, dec pw.2), hcomp, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨tab, htab⟩ := (hLt x).mp hx
    have htl : tab.length = 2 ^ NN c₀ x.length := htab.1
    obtain ⟨m, l, C, hm, hl, hCs, hCg, hW⟩ := hp x ⟨tab, (le_of_eq htl).trans (hkE x.length), htab⟩
    obtain ⟨hWl, hWc⟩ := hW
    have hl2 : l = 2 ^ NN c₀ x.length := (List.length_ofFn).symm.trans hWl
    obtain ⟨C', hC'g, hC'e, hC'l⟩ := hc₂ x.length m C (hm.trans (hK _))
      (fun g hg => ⟨basic_noMaj 0 g.op (hCg g hg).1,
        (hCg g hg).2.trans (hK2.trans (Nat.le_add_left _ _))⟩)
      (hCs.trans (hK _))
    refine ⟨E (m, C'), hC'l.trans (hc1 _), ?_⟩
    have key : ∀ a : ℕ × Circuit, a = G (Q x, (m, C')) →
        a.1 = x.length + c₀ * (Nat.log 2 (x.length + 2) + 1) ∧ (E a).length ≤ a.1 ^ c + c ∧
          Fanin2 a.2 ∧ ¬ ∃ y : Fin a.1 → Bool, a.2.eval (List.ofFn y) = true := by
      rintro a rfl
      obtain ⟨hq1, hq2, hq3, -⟩ := hQs x
      obtain ⟨hG1, hG2, hG3, -⟩ := hGs (NN c₀ x.length) (Q x) m C' hq1 hq2 hC'g
      refine ⟨hG1, ?_, hG2, ?_⟩
      · rw [hG1]
        refine hG3.trans ((Nat.add_le_add_right
          (Nat.pow_le_pow_left (Nat.add_le_add hq3 hC'l) cG) cG).trans ?_)
        exact hc2 x.length (NN c₀ x.length) (Nat.le_add_right _ _)
      · have hno : ∀ y : Fin (NN c₀ x.length) → Bool,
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
  · obtain ⟨wd, -, hwd⟩ := hx
    obtain ⟨h1, -, -, hun⟩ := hwd
    have h1' : (G (Q x, dec wd)).1 = NN c₀ x.length := h1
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

end SP110

namespace SP110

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

#print axioms SP110.reduce_of_hub
#print axioms SP110.transfer_of_hub
#print axioms SP110.transferAll_of_hub
