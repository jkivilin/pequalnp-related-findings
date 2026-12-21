import Mathlib

/-
  pathfinding/sp384/lean/KortenCore.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_1dd8cac2.
-/

/-!
# Range avoidance and the combinatorial core of Korten's reduction

Source: O. Korten, "The Hardest Explicit Construction" (FOCS 2021), Theorem 8 and its proof
sketch (the construction goes back to Jeřábek and to Goldreich–Goldwasser–Micali).

For `C : α → α × α` (think: `n` bits to `2n` bits):
* `leaf C x p` is the label reached from the root label `x` along the path `p` of the full
  binary tree in which a node labelled `a` has children labelled `(C a).1` and `(C a).2`;
  the map `x ↦ (p ↦ leaf C x p)` on paths of length `k` is the tree extension `C*`.
* `pull` walks back from the leaves with an inverter for `C`; it returns either a root label
  whose tree agrees with the given leaf labelling, or a pair outside the range of `C`.
* `Ckt` is a model of Boolean circuits with AND, OR, NOT and constant gates; `range_small`
  bounds the size of a circuit for a labelling in the range of `C*`.
* `korten_core` puts the three together.

Not modelled: running time, the NP oracle (it appears only as the abstract inverter), the
reduction of stretch `n + 1` to stretch `2n`, and the last `log n` index bits of Korten's
truth table (the circuits here output all `n` bits of a leaf at once).
-/

namespace SP384

open Finset

/-- `y` is a solution of range avoidance for `C`: it is outside the range. -/
def Avoids {α β : Type*} (C : α → β) (y : β) : Prop := y ∉ Set.range C

/-- Range avoidance is total when the codomain is larger (pigeonhole). -/
theorem exists_avoids {α β : Type*} [Fintype α] [Fintype β] (C : α → β)
    (h : Fintype.card α < Fintype.card β) : ∃ y, Avoids C y := by
  by_contra hne
  push Not at hne
  have hs : Function.Surjective C := fun y => by
    have := hne y
    simpa [Avoids] using this
  exact absurd (Fintype.card_le_of_surjective C hs) (not_le.mpr h)

section Tree

variable {α : Type*}

/-- The left (`false`) or right (`true`) half of a pair. -/
def sel (b : Bool) (z : α × α) : α := if b then z.2 else z.1

/-- The label at the end of path `p` (first step first) below a node labelled `x`. -/
def leaf (C : α → α × α) : α → List Bool → α
  | x, [] => x
  | x, b :: p => leaf C (sel b (C x)) p

/-- `y`, read on paths of length `k`, is in the range of the tree extension of `C`. -/
def InRangeStar (C : α → α × α) (k : ℕ) (y : List Bool → α) : Prop :=
  ∃ x, ∀ p : List Bool, p.length = k → leaf C x p = y p

/-- Walk back from the leaves: the root label of a depth-`k` tree with leaf labels `y`, or a
pair that the inverter could not invert. -/
def pull (C : α → α × α) (inv : α × α → Option α) : ℕ → (List Bool → α) → α ⊕ (α × α)
  | 0, y => Sum.inl (y [])
  | k + 1, y =>
    match pull C inv k (fun p => y (false :: p)) with
    | Sum.inr z => Sum.inr z
    | Sum.inl a =>
      match pull C inv k (fun p => y (true :: p)) with
      | Sum.inr z => Sum.inr z
      | Sum.inl b =>
        match inv (a, b) with
        | some x => Sum.inl x
        | none => Sum.inr (a, b)

/-- Number of inverter calls made by `pull` (bookkeeping that mirrors its definition). -/
def calls (C : α → α × α) (inv : α × α → Option α) : ℕ → (List Bool → α) → ℕ
  | 0, _ => 0
  | k + 1, y =>
    match pull C inv k (fun p => y (false :: p)) with
    | Sum.inr _ => calls C inv k (fun p => y (false :: p))
    | Sum.inl _ =>
      match pull C inv k (fun p => y (true :: p)) with
      | Sum.inr _ =>
        calls C inv k (fun p => y (false :: p)) + calls C inv k (fun p => y (true :: p))
      | Sum.inl _ =>
        calls C inv k (fun p => y (false :: p)) + calls C inv k (fun p => y (true :: p)) + 1

variable {C : α → α × α} {inv : α × α → Option α}

/-- A returned root label reproduces all the leaf labels. -/
theorem pull_inl (hs : ∀ z x, inv z = some x → C x = z) :
    ∀ (k : ℕ) (y : List Bool → α) (x : α), pull C inv k y = Sum.inl x →
      ∀ p : List Bool, p.length = k → leaf C x p = y p := by
  intro k
  induction k with
  | zero =>
    intro y x h p hp
    have hp' : p = [] := List.length_eq_zero_iff.mp hp
    subst hp'
    simp only [pull, Sum.inl.injEq] at h
    simp [leaf, h]
  | succ k ih =>
    intro y x h p hp
    cases hA : pull C inv k (fun p => y (false :: p)) with
    | inr z => simp [pull, hA] at h
    | inl a =>
      cases hB : pull C inv k (fun p => y (true :: p)) with
      | inr z => simp [pull, hA, hB] at h
      | inl b =>
        cases hI : inv (a, b) with
        | none => simp [pull, hA, hB, hI] at h
        | some x' =>
          simp only [pull, hA, hB, hI, Sum.inl.injEq] at h
          subst h
          have hC : C x' = (a, b) := hs _ _ hI
          cases p with
          | nil => simp at hp
          | cons c q =>
            have hq : q.length = k := by simpa using hp
            cases c with
            | false =>
              have := ih _ a hA q hq
              simpa [leaf, sel, hC] using this
            | true =>
              have := ih _ b hB q hq
              simpa [leaf, sel, hC] using this

/-- A returned pair is outside the range of `C`. -/
theorem pull_inr (hn : ∀ z, inv z = none → z ∉ Set.range C) :
    ∀ (k : ℕ) (y : List Bool → α) (z : α × α), pull C inv k y = Sum.inr z →
      z ∉ Set.range C := by
  intro k
  induction k with
  | zero =>
    intro y z h
    simp [pull] at h
  | succ k ih =>
    intro y z h
    cases hA : pull C inv k (fun p => y (false :: p)) with
    | inr z' =>
      simp only [pull, hA, Sum.inr.injEq] at h
      subst h
      exact ih _ _ hA
    | inl a =>
      cases hB : pull C inv k (fun p => y (true :: p)) with
      | inr z' =>
        simp only [pull, hA, hB, Sum.inr.injEq] at h
        subst h
        exact ih _ _ hB
      | inl b =>
        cases hI : inv (a, b) with
        | some x' => simp [pull, hA, hB, hI] at h
        | none =>
          simp only [pull, hA, hB, hI, Sum.inr.injEq] at h
          subst h
          exact hn _ hI

/-- The dichotomy: a leaf labelling outside the range of the tree extension yields a pair
outside the range of `C`. -/
theorem pull_avoids (hs : ∀ z x, inv z = some x → C x = z)
    (hn : ∀ z, inv z = none → z ∉ Set.range C) (k : ℕ) (y : List Bool → α)
    (hy : ¬ InRangeStar C k y) :
    ∃ z, pull C inv k y = Sum.inr z ∧ Avoids C z := by
  cases h : pull C inv k y with
  | inl x => exact absurd ⟨x, pull_inl hs k y x h⟩ hy
  | inr z => exact ⟨z, rfl, pull_inr hn k y z h⟩

/-- At most `2 ^ k - 1` inverter calls, one per inner node of the tree. -/
theorem calls_lt (k : ℕ) (y : List Bool → α) : calls C inv k y + 1 ≤ 2 ^ k := by
  induction k generalizing y with
  | zero => simp [calls]
  | succ k ih =>
    have h1 := ih (fun p => y (false :: p))
    have h2 := ih (fun p => y (true :: p))
    have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    cases hA : pull C inv k (fun p => y (false :: p)) with
    | inr z => simp only [calls, hA]; omega
    | inl a =>
      cases hB : pull C inv k (fun p => y (true :: p)) with
      | inr z => simp only [calls, hA, hB]; omega
      | inl b => simp only [calls, hA, hB]; omega

end Tree

/-! ### Circuits -/

/-- Boolean circuits with inputs indexed by `ι` and outputs by `κ`, as terms: a gate reads
inputs of the current stage, `seq` feeds one stage into the next, `both` and `tuple` put
circuits side by side on shared inputs, `wire` copies, permutes or drops wires. -/
inductive Ckt : Type → Type → Type 1
  | wire {ι κ : Type} (f : κ → ι) : Ckt ι κ
  | const {ι : Type} (b : Bool) : Ckt ι Unit
  | not {ι : Type} (i : ι) : Ckt ι Unit
  | and {ι : Type} (i j : ι) : Ckt ι Unit
  | or {ι : Type} (i j : ι) : Ckt ι Unit
  | seq {ι κ μ : Type} (c : Ckt ι κ) (d : Ckt κ μ) : Ckt ι μ
  | both {ι κ μ : Type} (c : Ckt ι κ) (d : Ckt ι μ) : Ckt ι (κ ⊕ μ)
  | tuple {ι κ : Type} [Fintype κ] (f : κ → Ckt ι Unit) : Ckt ι κ

namespace Ckt

/-- The function computed. -/
def eval : {ι κ : Type} → Ckt ι κ → (ι → Bool) → (κ → Bool)
  | _, _, .wire f, x => fun j => x (f j)
  | _, _, .const b, _ => fun _ => b
  | _, _, .not i, x => fun _ => !x i
  | _, _, .and i j, x => fun _ => x i && x j
  | _, _, .or i j, x => fun _ => x i || x j
  | _, _, .seq c d, x => d.eval (c.eval x)
  | _, _, .both c d, x => Sum.elim (c.eval x) (d.eval x)
  | _, _, @Ckt.tuple _ _ _ f, x => fun i => (f i).eval x ()

/-- Number of gates: constants, NOT, AND and OR count one each; wiring is free. -/
def size : {ι κ : Type} → Ckt ι κ → ℕ
  | _, _, .wire _ => 0
  | _, _, .const _ => 1
  | _, _, .not _ => 1
  | _, _, .and _ _ => 1
  | _, _, .or _ _ => 1
  | _, _, .seq c d => c.size + d.size
  | _, _, .both c d => c.size + d.size
  | _, κ, @Ckt.tuple _ _ inst f => @Finset.sum κ ℕ _ (@Finset.univ κ inst) (fun i => (f i).size)

end Ckt

section Small

variable {ι : Type} [Fintype ι]

/-- One output bit of the selector: `r i` if the control bit is set, else `l i`. -/
def mux1 (i : ι) : Ckt (Unit ⊕ (ι ⊕ ι)) Unit :=
  .seq (.both (.wire id) (.not (Sum.inl ())))
    (.seq (.both (.and (Sum.inl (Sum.inr (Sum.inl i))) (Sum.inr ()))
                 (.and (Sum.inl (Sum.inr (Sum.inr i))) (Sum.inl (Sum.inl ()))))
          (.or (Sum.inl ()) (Sum.inr ())))

/-- The selector on all bits. -/
def mux : Ckt (Unit ⊕ (ι ⊕ ι)) ι := .tuple mux1

theorem mux_eval (v : Unit ⊕ (ι ⊕ ι) → Bool) (i : ι) :
    (mux (ι := ι)).eval v i =
      if v (Sum.inl ()) then v (Sum.inr (Sum.inr i)) else v (Sum.inr (Sum.inl i)) := by
  simp only [mux, mux1, Ckt.eval, Sum.elim_inl, Sum.elim_inr, id]
  cases v (Sum.inl ()) <;> simp

theorem mux_size : (mux (ι := ι)).size = 4 * Fintype.card ι := by
  simp [mux, mux1, Ckt.size, Finset.card_univ, mul_comm]

/-- One level of the tree: from a node label and the remaining path to the chosen child's
label and the rest of the path. -/
def step (cC : Ckt ι (ι ⊕ ι)) (k : ℕ) : Ckt (ι ⊕ Fin (k + 1)) (ι ⊕ Fin k) :=
  .both
    (.seq (.both (.wire (fun _ : Unit => Sum.inr 0)) (.seq (.wire Sum.inl) cC)) mux)
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp384/lean/KortenCore.lean · wm__gh_jkivilin_1dd8cac2_1
    (.wire (fun j => Sum.inr j.succ))

/-- `k` levels: from a root label and a path of length `k` to the leaf label. -/
def descend (cC : Ckt ι (ι ⊕ ι)) : (k : ℕ) → Ckt (ι ⊕ Fin k) ι
  | 0 => .wire Sum.inl
  | k + 1 => .seq (step cC k) (descend cC k)

private theorem wm__gh_jkivilin_1dd8cac2_1 : True := trivial

theorem descend_size (cC : Ckt ι (ι ⊕ ι)) (k : ℕ) :
    (descend cC k).size = k * (cC.size + 4 * Fintype.card ι) := by
  induction k with
  | zero => simp [descend, Ckt.size]
  | succ k ih =>
    simp only [descend, step, Ckt.size, ih, mux_size]
    ring

variable {C : (ι → Bool) → (ι → Bool) × (ι → Bool)}

theorem descend_eval {cC : Ckt ι (ι ⊕ ι)}
    (hC : ∀ s, cC.eval s = Sum.elim (C s).1 (C s).2) :
    ∀ (k : ℕ) (v : ι ⊕ Fin k → Bool),
      (descend cC k).eval v = leaf C (fun i => v (Sum.inl i)) (List.ofFn (fun j => v (Sum.inr j))) := by
  intro k
  induction k with
  | zero =>
    intro v
    simp [descend, Ckt.eval, leaf]
  | succ k ih =>
    intro v
    have hstep : (step cC k).eval v =
        Sum.elim (sel (v (Sum.inr 0)) (C (fun i => v (Sum.inl i))))
          (fun j => v (Sum.inr j.succ)) := by
      funext w
      cases w with
      | inl i =>
        simp only [step, Ckt.eval, Sum.elim_inl, mux_eval, Sum.elim_inr, hC, sel]
        cases v (Sum.inr 0) <;> simp
      | inr j => simp [step, Ckt.eval]
    simp only [descend, Ckt.eval, ih, hstep, Sum.elim_inl, Sum.elim_inr, List.ofFn_succ, leaf]

/-- Every labelling in the range of the tree extension is computed, as a function of the
path, by a circuit of size at most `n + k * (|C| + 4 n)`. -/
theorem range_small {cC : Ckt ι (ι ⊕ ι)}
    (hC : ∀ s, cC.eval s = Sum.elim (C s).1 (C s).2) (k : ℕ) (x : ι → Bool) :
    ∃ D : Ckt (Fin k) ι,
      D.size ≤ Fintype.card ι + k * (cC.size + 4 * Fintype.card ι) ∧
      ∀ p : Fin k → Bool, D.eval p = leaf C x (List.ofFn p) := by
  refine ⟨.seq (.both (.tuple (fun i => .const (x i))) (.wire id)) (descend cC k), ?_, ?_⟩
  · simp [Ckt.size, descend_size, Finset.card_univ]
  · intro p
    simp [Ckt.eval, descend_eval hC]

/-- Korten's reduction, combinatorial core: if the labelling `y` of the `2 ^ k` leaves is not
computed by any circuit of size `n + k * (|C| + 4 n)` on the `k` path bits, then walking back
with an inverter for `C` finds a pair outside the range of `C`. -/
theorem korten_core {cC : Ckt ι (ι ⊕ ι)}
    (hC : ∀ s, cC.eval s = Sum.elim (C s).1 (C s).2)
    {inv : (ι → Bool) × (ι → Bool) → Option (ι → Bool)}
    (hs : ∀ z x, inv z = some x → C x = z)
    (hn : ∀ z, inv z = none → z ∉ Set.range C)
    (k : ℕ) (y : List Bool → (ι → Bool))
    (hard : ∀ D : Ckt (Fin k) ι,
      D.size ≤ Fintype.card ι + k * (cC.size + 4 * Fintype.card ι) →
      ∃ p : Fin k → Bool, D.eval p ≠ y (List.ofFn p)) :
    ∃ z, pull C inv k y = Sum.inr z ∧ Avoids C z := by
  apply pull_avoids hs hn
  rintro ⟨x, hx⟩
  obtain ⟨D, hsz, hD⟩ := range_small hC k x
  obtain ⟨p, hp⟩ := hard D hsz
  exact hp (by rw [hD p, hx _ (List.length_ofFn)])

end Small

/-! ### Small checks that the definitions do what they say -/

section Sanity

/-- A toy map `Bool → Bool × Bool` with range `{(false, true), (true, false)}`. -/
def toyC (x : Bool) : Bool × Bool := (x, !x)

/-- Its exact inverter. -/
def toyInv (z : Bool × Bool) : Option Bool :=
  if z = (false, true) then some false else if z = (true, false) then some true else none

example : pull toyC toyInv 1 (fun _ => true) = Sum.inr (true, true) := by decide
example : pull toyC toyInv 2 (fun p => leaf toyC true p) = Sum.inl true := by decide
example : calls toyC toyInv 2 (fun p => leaf toyC true p) = 3 := by decide
example : leaf toyC true [true, false] = false := by decide
example : (mux (ι := Fin 2)).size = 8 := by simp [mux_size]

end Sanity

end SP384

#print axioms SP384.exists_avoids
#print axioms SP384.pull_inl
#print axioms SP384.pull_inr
#print axioms SP384.pull_avoids
#print axioms SP384.calls_lt
#print axioms SP384.range_small
#print axioms SP384.korten_core

-- End of pathfinding/sp384/lean/KortenCore.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_1dd8cac2
