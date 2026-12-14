import SP271.Pairing
import SP271.IterMeasure
import SP271.Transducer
import SP271.Reverse
import SP271.ConstList

/-
  machine-kit/SP271/PT.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_5df37d2a.
-/

/-!
# Polynomial-time string functions: a small algebra

`PT f` says that `f : List Bool → List Bool` is computable in polynomial time in the sense of
`PEqualNP.Library.ComputableInPolyTime` (strings encoded as themselves). Pairs of strings are coded as
strings by `pr`, so that every construction stays inside one type. The closure lemmas (`PT.comp`, `PT.pair`,
`PT.fst`, `PT.snd`, `PT.ite`, `PT.iter`, `PT.of_fst`) let a decision procedure be written as an ordinary
function and shown polynomial-time without touching a machine.
-/

namespace SP271

open PEqualNP.Library SP271.Machines

/-- Polynomial-time computable string functions. -/
def PT (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f

/-- The pair code: each bit of `x` preceded by `true`, then `false`, then `y` as it is. -/
def pr (x y : List Bool) : List Bool := x.flatMap (fun b => [true, b]) ++ false :: y

/-- First component of a coded pair (total). -/
def fstS : List Bool → List Bool
  | true :: b :: l => b :: fstS l
  | _ => []

/-- Second component of a coded pair (total). -/
def sndS : List Bool → List Bool
  | true :: _ :: l => sndS l
  | false :: l => l
  | _ => []

@[simp] theorem fstS_pr (x y : List Bool) : fstS (pr x y) = x := by
  induction x with
  | nil => simp [pr, fstS]
  | cons b x ih => simpa [pr, fstS] using ih

@[simp] theorem sndS_pr (x y : List Bool) : sndS (pr x y) = y := by
  induction x with
  | nil => simp [pr, sndS]
  | cons b x ih => simpa [pr, sndS] using ih

theorem pr_length (x y : List Bool) : (pr x y).length = 2 * x.length + 1 + y.length := by
  induction x with
  | nil => simp [pr]; omega
  | cons b x ih => simp [pr] at ih ⊢; omega

theorem fstS_length (z : List Bool) : 2 * (fstS z).length ≤ z.length := by
  induction z using fstS.induct with
  | case1 b l ih => simp [fstS]; omega
  | case2 z h => rw [fstS]; · simp
                 · exact h

theorem sndS_length (z : List Bool) : (sndS z).length ≤ z.length := by
  induction z using sndS.induct with
  | case1 b l ih => simp [sndS]; omega
  | case2 l => simp [sndS]
  | case3 z h1 h2 => rw [sndS]; · simp
                     · exact h1
                     · exact h2

/-! ## The two bridges between `pr` and `encodePair` -/

inductive UQ : Type
  | mark | bit | rest
  deriving DecidableEq

instance : Fintype UQ := Fintype.ofList [.mark, .bit, .rest] (fun x => by cases x <;> simp)

def uδ : UQ → Bool → UQ × Option (Bool ⊕ Bool)
  | .mark, true => (.bit, none)
  | .mark, false => (.rest, none)
  | .bit, b => (.mark, some (Sum.inl b))
  | .rest, b => (.rest, some (Sum.inr b))

theorem u_rest (l : List Bool) :
    fstRun uδ (fun _ => none) UQ.rest l = l.map Sum.inr := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [fstRun, uδ, ih]

theorem u_mark (z : List Bool) :
    fstRun uδ (fun _ => none) UQ.mark z = encodePair (fstS z, sndS z) := by
  induction z using fstS.induct with
  | case1 b l ih =>
    simp only [fstRun, uδ, fstS, sndS, encodePair, List.map_cons, Option.toList] at ih ⊢
    simpa using ih
  | case2 z h =>
    match z, h with
    | [], _ => rfl
    | [true], _ => rfl
    | false :: l, _ => simp [fstRun, uδ, u_rest, fstS, sndS, encodePair]
    | true :: b :: l, h => exact absurd rfl (h b l)

/-- Unpairing: from the string code to the two-letter pair encoding. -/
theorem cpt_unpair :
    ComputableInPolyTime (fun x : List Bool => x) encodePair
      (fun z : List Bool => (fstS z, sndS z)) :=
  fst_polyTime _ _ _ uδ (fun _ => none) UQ.mark (fun z => (u_mark z).symm)

def pδ : Bool → (Bool ⊕ Bool) → Bool × Option Bool × Option Bool
  | false, Sum.inl b => (false, some true, some b)
  | false, Sum.inr b => (true, some false, some b)
  | true, Sum.inl b => (true, some b, none)
  | true, Sum.inr b => (true, some b, none)

def pfin : Bool → Option Bool
  | false => some false
  | true => none

theorem p_true (y : List Bool) : fstRun2 pδ pfin true (y.map Sum.inr) = y := by
  induction y with
  | nil => rfl
  | cons b y ih => simp [fstRun2, pδ, ih]

theorem p_false (x y : List Bool) :
    fstRun2 pδ pfin false (encodePair (x, y)) = pr x y := by
  induction x with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y => simp [encodePair, fstRun2, pδ, p_true, pr]
  | cons b x ih =>
    simp only [encodePair, List.map_cons, List.cons_append, fstRun2, pδ, pr, List.flatMap_cons] at ih ⊢
    simpa using ih

/-- Pairing: from the two-letter pair encoding to the string code. -/
theorem cpt_mkpair :
    ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => pr p.1 p.2) :=
  fst2_polyTime _ _ _ pδ pfin false (fun p => (p_false p.1 p.2).symm)

/-! ## Closure lemmas -/

theorem PT.comp {f g : List Bool → List Bool} (hg : PT g) (hf : PT f) : PT (fun z => g (f z)) :=
  cpt_comp hf hg

theorem PT.id : PT (fun z => z) := cpt_id

theorem PT.const (l : List Bool) : PT (fun _ => l) := constList_polyTime l

theorem PT.reverse : PT (fun z => z.reverse) := ⟨Rev.reverseComputable⟩

theorem PT.congr {f g : List Bool → List Bool} (hf : PT f) (h : ∀ z, f z = g z) : PT g := by
  have : f = g := funext h
  rwa [← this]

theorem PT.pair {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) :
    PT (fun z => pr (f z) (g z)) :=
  cpt_comp (cpt_pair hf hg) cpt_mkpair

theorem PT.fst : PT fstS :=
  show PT (fun z => (fstS z, sndS z).1) from cpt_comp cpt_unpair cpt_fst

theorem PT.snd : PT sndS :=
  show PT (fun z => (fstS z, sndS z).2) from cpt_comp cpt_unpair cpt_snd

/-- A function of a pair, polynomial-time on the two-letter encoding, read on the string code. -/
theorem PT.of_pair {H : List Bool × List Bool → List Bool}
    (h : ComputableInPolyTime encodePair (fun x : List Bool => x) H) :
    PT (fun z => H (fstS z, sndS z)) :=
  cpt_comp cpt_unpair h

/-- A function of two polynomial-time arguments. -/
theorem PT.of_pair₂ {H : List Bool × List Bool → List Bool}
    (h : ComputableInPolyTime encodePair (fun x : List Bool => x) H)
    {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) : PT (fun z => H (f z, g z)) :=
  cpt_comp (cpt_pair hf hg) h

theorem PT.append {f g : List Bool → List Bool} (hf : PT f) (hg : PT g) :
    PT (fun z => f z ++ g z) :=
  PT.of_pair₂ cpt_append hf hg

/-- A Boolean answer as a one-letter string. -/
theorem cpt_of_bool {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (h : ComputableInPolyTime ea Computability.encodeBool f) :
    ComputableInPolyTime ea (fun x : List Bool => x) (fun a => [f a]) := by
  obtain ⟨c⟩ := h
  exact ⟨⟨c.toTM2ComputableAux, c.time, c.outputsFun⟩⟩

/-- A finite-state transducer on bits. -/
theorem PT.of_fst {Q : Type} [Fintype Q] (δ : Q → Bool → Q × Option Bool) (fin : Q → Option Bool)
    (q₀ : Q) : PT (fun z => fstRun δ fin q₀ z) :=
  fst_polyTime _ _ _ δ fin q₀ (fun _ => rfl)

/-- A finite-state transducer on bits writing up to two bits per step. -/
theorem PT.of_fst2 {Q : Type} [Fintype Q] (δ : Q → Bool → Q × Option Bool × Option Bool)
    (fin : Q → Option Bool) (q₀ : Q) : PT (fun z => fstRun2 δ fin q₀ z) :=
  fst2_polyTime _ _ _ δ fin q₀ (fun _ => rfl)

/-- Bounded iteration: `g` applied `|sndS z|` times to `fstS z`, when `g` lengthens its argument by at most a
measure that `g` does not increase and that is at most linear in the length. -/
theorem PT.iter {g : List Bool → List Bool} (hg : PT g) (m : List Bool → ℕ) (a : ℕ)
    (hm : ∀ y, m (g y) ≤ m y) (hlen : ∀ y, (g y).length ≤ y.length + m y)
    (ha : ∀ y, m y ≤ a * y.length + a) :
    PT (fun z => g^[(sndS z).length] (fstS z)) := by
  obtain ⟨c⟩ := hg
  exact PT.of_pair (H := fun p => g^[p.2.length] p.1)
    (Iter.iter_polyTime_measure g c m a hm hlen ha)

/-- Iteration of a function that never lengthens its argument. -/
theorem PT.iter_le {g : List Bool → List Bool} (hg : PT g) (hlen : ∀ y, (g y).length ≤ y.length) :
    PT (fun z => g^[(sndS z).length] (fstS z)) :=
  PT.iter hg (fun _ => 0) 0 (fun _ => le_rfl) (fun y => by simpa using hlen y) (fun _ => by simp)

/-- Iteration with polynomial-time start value and counter. -/
theorem PT.iter₂ {g s u : List Bool → List Bool} (hg : PT g) (hlen : ∀ y, (g y).length ≤ y.length)
    (hs : PT s) (hu : PT u) : PT (fun z => g^[(u z).length] (s z)) :=
  ((PT.iter_le hg hlen).comp (PT.pair hs hu)).congr (fun z => by simp)

end SP271

#print axioms SP271.PT.pair
#print axioms SP271.PT.iter₂
#print axioms SP271.PT.fst

-- End of machine-kit/SP271/PT.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_5df37d2a
