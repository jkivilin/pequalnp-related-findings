import Mathlib
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexity
import PEqualNP.MetaComplexity.Helpers.Shannon

/-
  pathfinding/sp359/lean/SP359All.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_065d9ebb.
-/

/-
Side project 359: single-file version of Network.lean + Distinct.lean + Parity.lean + Axioms.lean,
concatenated unchanged except for the local imports, so it compiles with a plain `lake env lean`.
THIS IS A FORMAL REDUCTION CONDITIONAL ON AN UNVERIFIED IMPORTED BOUND, NOT A LOWER BOUND.
-/
/-
Side project 359, file 1 of 3: Network.lean.

THIS IS A FORMAL REDUCTION CONDITIONAL ON AN UNVERIFIED IMPORTED BOUND, NOT A LOWER BOUND.
The imported bound is display (49) of Zhou, arXiv 2611.38525v3 (attributed there to an OpenAI
manuscript, Theorem 2.2; the circuit consequence is credited there to Weis). It enters only in
Distinct.lean and Parity.lean, as an explicit hypothesis of the theorems that use it, never as an
axiom. This file says nothing about (49).

Contents (Zhou, Section 7.3):
* D1-D4: exact bit networks (Definition 7.13), their value, volume, the truth-tensor representation
  (Definition 7.14) and `VolLE f v` ("vol_F2(T_f) <= v").
* T1: Lemma 7.15 on the hub `Circuit` type, every commutative semiring: a circuit whose gates read at
  most two wires each (any `GateOp`) gives an exact trivalent network of volume
  <= 9 * size + 2 * n + 4 (<= 10 * size + 3 * n + 5, the constant of side project 357).
* T2: its contrapositive.
* Renaming exterior legs (`VolLE.perm`), non-vacuity (`volLE_every`: every function has a network),
  the exterior count (`VolLE.card_le`), sanity instances (`twoTerms_zmod2`, `andCircuit_net`).
-/

namespace SP359

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.Helpers (wiresFrom wires_eq wiresFrom_append wiresFrom_prefix
  length_wiresFrom)

theorem ifPos {c : Prop} [Decidable c] {α : Sort _} {t e : α} (h : c) :
    (if c then t else e) = t := by simp [h]

theorem ifNeg {c : Prop} [Decidable c] {α : Sort _} {t e : α} (h : ¬ c) :
    (if c then t else e) = e := by simp [h]

theorem difPos {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬ c → α} (h : c) :
    dite c t e = t h := by simp [h]

theorem difNeg {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    dite c t e = e h := by simp [h]

/-! ## D1-D2: networks -/

/-- A vertex: `arity` argument positions, a table from the bits on its positions to `K`, and a
label for each position (an exterior leg or an internal wire). -/
structure Vtx (K L : Type) where
  arity : ℕ
  table : (Fin arity → Bool) → K
  label : Fin arity → L

namespace Vtx
variable {K L L' : Type}

/-- The table entry of `v` when every label `l` carries the bit `a l`. -/
def eval (v : Vtx K L) (a : L → Bool) : K := v.table (fun j => a (v.label j))

/-- Rename the labels. -/
def relabel (f : L → L') (v : Vtx K L) : Vtx K L' := ⟨v.arity, v.table, fun j => f (v.label j)⟩

@[simp] theorem eval_relabel (f : L → L') (v : Vtx K L) (a : L' → Bool) :
    (v.relabel f).eval a = v.eval (fun l => a (f l)) := rfl

@[simp] theorem arity_relabel (f : L → L') (v : Vtx K L) : (v.relabel f).arity = v.arity := rfl

end Vtx

/-- The labels of all positions of a vertex list, in order. -/
def vlabels {K L : Type} (vs : List (Vtx K L)) : List L := vs.flatMap (fun v => List.ofFn v.label)

theorem vlabels_append {K L : Type} (a b : List (Vtx K L)) :
    vlabels (a ++ b) = vlabels a ++ vlabels b := by
  simp [vlabels, List.flatMap_append]

theorem vlabels_map {K L L' : Type} (f : L → L') (vs : List (Vtx K L)) :
    vlabels (vs.map (Vtx.relabel f)) = (vlabels vs).map f := by
  simp [vlabels, List.flatMap_map, List.map_flatMap, Vtx.relabel, List.map_ofFn,
    Function.comp_def]

/-- A bit network (Zhou, Definition 7.13) with exterior legs indexed by `E` and `W` internal
wires. Each argument position of each vertex carries one label: `Sum.inl e` (exterior leg `e`)
or `Sum.inr i` (internal wire `i`). Loops, parallel wires, arity-0 vertices and disconnected
networks are allowed. `WF` below says that this is a pairing of positions as in the paper. -/
structure Net (K E : Type) where
  W : ℕ
  verts : List (Vtx K (E ⊕ Fin W))

namespace Net
variable {K E E' : Type}

/-- The labels of all positions, in order. -/
def labels (net : Net K E) : List (E ⊕ Fin net.W) := vlabels net.verts

/-- Well-formed: every exterior leg is the label of exactly one position (so the exterior
positions are in bijection with `E`), every internal wire the label of exactly two positions (it
pairs two distinct positions). Every position has one label, so it is in at most one pair. -/
def WF [DecidableEq E] (net : Net K E) : Prop :=
  (∀ e : E, net.labels.count (Sum.inl e) = 1) ∧ (∀ i : Fin net.W, net.labels.count (Sum.inr i) = 2)

/-- Trivalent: every vertex has arity at most three. -/
def Trivalent (net : Net K E) : Prop := ∀ v ∈ net.verts, v.arity ≤ 3

/-- The represented array (Definition 7.13): for exterior bits `x`, the sum over all internal
assignments `σ` of the product of all table entries. -/
def value [CommSemiring K] (net : Net K E) (x : E → Bool) : K :=
  ∑ σ : Fin net.W → Bool, (net.verts.map (fun v => v.eval (Sum.elim x σ))).prod

/-- Volume: vertices + internal wires + exterior wires. -/
def volume [Fintype E] (net : Net K E) : ℕ := net.verts.length + net.W + Fintype.card E

/-! ### The one composition step: relabel some exterior legs and add vertices -/

/-- Old labels after `extend`: an exterior leg `e` goes to `ψ e` (a new exterior leg, or one of
the `w` new internal wires), an old internal wire keeps its number. -/
def extMap {W : ℕ} (w : ℕ) (ψ : E → E' ⊕ Fin w) : E ⊕ Fin W → E' ⊕ Fin (W + w) :=
  Sum.elim (fun e => Sum.map id (Fin.natAdd W) (ψ e)) (fun i => Sum.inr (Fin.castAdd w i))

/-- Labels of the added vertices. -/
def newMap (W : ℕ) {w : ℕ} : E' ⊕ Fin w → E' ⊕ Fin (W + w) := Sum.map id (Fin.natAdd W)

/-- Add `w` internal wires and the vertices `new`, and send each old exterior leg `e` to `ψ e`. -/
def extend (net : Net K E) (w : ℕ) (ψ : E → E' ⊕ Fin w) (new : List (Vtx K (E' ⊕ Fin w))) :
    Net K E' where
  W := net.W + w
  verts := net.verts.map (Vtx.relabel (extMap w ψ)) ++ new.map (Vtx.relabel (newMap net.W))

theorem value_extend [CommSemiring K] (net : Net K E) (w : ℕ) (ψ : E → E' ⊕ Fin w)
    (new : List (Vtx K (E' ⊕ Fin w))) (x : E' → Bool) :
    (net.extend w ψ new).value x = ∑ τ : Fin w → Bool,
      net.value (fun e => Sum.elim x τ (ψ e)) * (new.map (fun v => v.eval (Sum.elim x τ))).prod := by
  show ∑ σ : Fin (net.W + w) → Bool, ((net.verts.map (Vtx.relabel (extMap w ψ)) ++
      new.map (Vtx.relabel (newMap net.W))).map (fun v => v.eval (Sum.elim x σ))).prod = _
  unfold value
  simp only [List.map_append, List.prod_append, List.map_map]
  rw [← (Fin.appendEquiv net.W w).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  congr 1
  · congr 1
    apply List.map_congr_left
    intro v _
    simp only [Function.comp, Vtx.eval_relabel]
    congr 1
    funext l
    rcases l with e | i
    · simp only [extMap, Sum.elim_inl]
      rcases ψ e with e' | j
      · simp
      · simp [Fin.appendEquiv]
    · simp [extMap, Fin.appendEquiv]
  · congr 1
    apply List.map_congr_left
    intro v _
    simp only [Function.comp, Vtx.eval_relabel]
    congr 1
    funext l
    rcases l with e | j
    · simp [newMap]
    · simp [newMap, Fin.appendEquiv]

theorem labels_extend (net : Net K E) (w : ℕ) (ψ : E → E' ⊕ Fin w)
    (new : List (Vtx K (E' ⊕ Fin w))) :
    (net.extend w ψ new).labels = net.labels.map (extMap w ψ) ++ (vlabels new).map (newMap net.W) := by
  simp [labels, extend, vlabels_append, vlabels_map]

theorem castAdd_ne_natAdd {W w : ℕ} (i : Fin W) (j : Fin w) :
    Fin.castAdd w i ≠ Fin.natAdd W j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem extMap_injective {W w : ℕ} (ψ : E → E' ⊕ Fin w) (hψ : Function.Injective ψ) :
    Function.Injective (extMap (W := W) w ψ) := by
  intro a b h
  rcases a with e1 | i1 <;> rcases b with e2 | i2
  · simp only [extMap, Sum.elim_inl] at h
    have hinj : Function.Injective (Sum.map (id : E' → E') (Fin.natAdd W : Fin w → Fin (W + w))) :=
      Sum.map_injective.2 ⟨fun _ _ h => h, Fin.natAdd_injective w W⟩
    rw [hψ (hinj h)]
  · simp only [extMap, Sum.elim_inl, Sum.elim_inr] at h
    rcases hp : ψ e1 with e' | j <;> rw [hp] at h <;> simp at h
    exact absurd h.symm (castAdd_ne_natAdd _ _)
  · simp only [extMap, Sum.elim_inl, Sum.elim_inr] at h
    rcases hp : ψ e2 with e' | j <;> rw [hp] at h <;> simp at h
    exact absurd h (castAdd_ne_natAdd _ _)
  · simp only [extMap, Sum.elim_inr, Sum.inr.injEq] at h
    rw [Fin.castAdd_injective _ _ h]

theorem newMap_injective (W : ℕ) {w : ℕ} : Function.Injective (newMap (E' := E') W (w := w)) :=
  Sum.map_injective.2 ⟨fun _ _ h => h, Fin.natAdd_injective w W⟩

theorem wf_extend [DecidableEq E] [DecidableEq E'] (net : Net K E) (hnet : net.WF) (w : ℕ)
    (ψ : E → E' ⊕ Fin w) (new : List (Vtx K (E' ⊕ Fin w))) (hψ : Function.Injective ψ)
    (h1a : ∀ e e', ψ e = Sum.inl e' → (vlabels new).count (Sum.inl e') = 0)
    (h1b : ∀ e', (∀ e, ψ e ≠ Sum.inl e') → (vlabels new).count (Sum.inl e') = 1)
    (h2a : ∀ e j, ψ e = Sum.inr j → (vlabels new).count (Sum.inr j) = 1)
    (h2b : ∀ j, (∀ e, ψ e ≠ Sum.inr j) → (vlabels new).count (Sum.inr j) = 2) :
    (net.extend w ψ new).WF := by
  have hext := extMap_injective (W := net.W) ψ hψ
  have hnew := newMap_injective (E' := E') net.W (w := w)
  constructor
  · intro e'
    show List.count (Sum.inl e' : E' ⊕ Fin (net.W + w)) ((net.extend w ψ new).labels) = 1
    rw [labels_extend, List.count_append]
    have hn : (List.map (newMap net.W) (vlabels new)).count (Sum.inl e')
        = (vlabels new).count (Sum.inl e') := by
      have := List.count_map_of_injective (vlabels new) (newMap (E' := E') net.W) hnew (Sum.inl e')
      simpa [newMap] using this
    rw [hn]
    by_cases hex : ∃ e, ψ e = Sum.inl e'
    · obtain ⟨e, he⟩ := hex
      have := List.count_map_of_injective net.labels _ hext (Sum.inl e)
      have hm : extMap (W := net.W) w ψ (Sum.inl e) = Sum.inl e' := by simp [extMap, he]
      rw [hm] at this
      rw [this, hnet.1 e, h1a e e' he]
    · have h0 : (List.map (extMap w ψ) net.labels).count (Sum.inl e') = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        obtain ⟨l, _, hl⟩ := List.mem_map.1 hmem
        rcases l with e | i
        · simp only [extMap, Sum.elim_inl] at hl
          rcases hp : ψ e with e'' | j <;> rw [hp] at hl <;> simp at hl
          exact hex ⟨e, by rw [hp, hl]⟩
        · simp [extMap] at hl
      rw [h0, h1b e' (fun e he => hex ⟨e, he⟩)]
  · intro k
    show List.count (Sum.inr k : E' ⊕ Fin (net.W + w)) ((net.extend w ψ new).labels) = 2
    rw [labels_extend, List.count_append]
    induction k using Fin.addCases with
    | left i =>
      have ho := List.count_map_of_injective net.labels _ hext (Sum.inr i)
      have hm : extMap (W := net.W) w ψ (Sum.inr i) = Sum.inr (Fin.castAdd w i) := rfl
      rw [hm] at ho
      rw [ho, hnet.2 i]
      have : (List.map (newMap net.W) (vlabels new)).count (Sum.inr (Fin.castAdd w i)) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        obtain ⟨l, _, hl⟩ := List.mem_map.1 hmem
        rcases l with e | j
        · simp [newMap] at hl
        · simp only [newMap, Sum.map_inr, Sum.inr.injEq] at hl
          exact castAdd_ne_natAdd i j hl.symm
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp359/lean/SP359All.lean · wm__gh_jkivilin_065d9ebb_1
      rw [this]
    | right j =>
      have hn : (List.map (newMap net.W) (vlabels new)).count (Sum.inr (Fin.natAdd net.W j))
          = (vlabels new).count (Sum.inr j) := by
        have := List.count_map_of_injective (vlabels new) (newMap (E' := E') net.W) hnew (Sum.inr j)
        simpa [newMap] using this
      rw [hn]
      by_cases hex : ∃ e, ψ e = Sum.inr j
      · obtain ⟨e, he⟩ := hex
        have := List.count_map_of_injective net.labels _ hext (Sum.inl e)
        have hm : extMap (W := net.W) w ψ (Sum.inl e) = Sum.inr (Fin.natAdd net.W j) := by
          simp [extMap, he]
        rw [hm] at this
        rw [this, hnet.1 e, h2a e j he]
      · have h0 : (List.map (extMap w ψ) net.labels).count (Sum.inr (Fin.natAdd net.W j)) = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          obtain ⟨l, _, hl⟩ := List.mem_map.1 hmem
          rcases l with e | i
          · simp only [extMap, Sum.elim_inl] at hl
            rcases hp : ψ e with e'' | j' <;> rw [hp] at hl <;> simp at hl
            exact hex ⟨e, by rw [hp, hl]⟩
          · simp only [extMap, Sum.elim_inr, Sum.inr.injEq] at hl
            exact castAdd_ne_natAdd i j hl
        rw [h0, h2b j (fun e he => hex ⟨e, he⟩)]

private theorem wm__gh_jkivilin_065d9ebb_1 : True := trivial

theorem trivalent_extend (net : Net K E) (hnet : net.Trivalent) (w : ℕ) (ψ : E → E' ⊕ Fin w)
    (new : List (Vtx K (E' ⊕ Fin w))) (hnew : ∀ v ∈ new, v.arity ≤ 3) :
    (net.extend w ψ new).Trivalent := by
  show ∀ v ∈ net.verts.map (Vtx.relabel (extMap w ψ)) ++ new.map (Vtx.relabel (newMap net.W)),
    v.arity ≤ 3
  intro v hv
  rw [List.mem_append, List.mem_map, List.mem_map] at hv
  rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact hnet u hu
  · exact hnew u hu

@[simp] theorem W_extend (net : Net K E) (w : ℕ) (ψ : E → E' ⊕ Fin w)
    (new : List (Vtx K (E' ⊕ Fin w))) : (net.extend w ψ new).W = net.W + w := rfl

@[simp] theorem length_extend (net : Net K E) (w : ℕ) (ψ : E → E' ⊕ Fin w)
    (new : List (Vtx K (E' ⊕ Fin w))) :
    (net.extend w ψ new).verts.length = net.verts.length + new.length := by
  simp [extend]

end Net

/-! ## The gadgets of Lemma 7.15 -/

section Gadgets
variable {K L : Type} [CommSemiring K]

/-- Unary table (1, 1): closes a leg, i.e. sums it out ("constant-one table"). -/
def closerV (l : L) : Vtx K L := ⟨1, fun _ => 1, fun _ => l⟩

/-- Three-index equality table. -/
def eqV (a b c : L) : Vtx K L :=
  ⟨3, fun t => if t 0 = t 1 ∧ t 1 = t 2 then 1 else 0, ![a, b, c]⟩

/-- Unary table (1, 0): its leg carries `false` (a reference to a wire that does not exist). -/
def falseV (l : L) : Vtx K L := ⟨1, fun t => if t 0 = false then 1 else 0, fun _ => l⟩

/-- Unary pin (0, 1): its leg carries `true`. -/
def pinV (l : L) : Vtx K L := ⟨1, fun t => if t 0 = true then 1 else 0, fun _ => l⟩

/-- Gate table `1{c = op(inputs)}` on positions `(a, b, c)`; the gate reads the first `k` of
`a, b` (`k ≤ 2` is the fan-in). -/
def gateV (op : GateOp) (k : ℕ) (a b c : L) : Vtx K L :=
  ⟨3, fun t => if t 2 = op.eval ([t 0, t 1].take k) then 1 else 0, ![a, b, c]⟩

/-- Arity-0 vertex with table `0`. -/
def zeroV : Vtx K L := ⟨0, fun _ => 0, Fin.elim0⟩

@[simp] theorem closerV_eval (l : L) (a : L → Bool) : (closerV l : Vtx K L).eval a = 1 := rfl
@[simp] theorem eqV_eval (x y z : L) (a : L → Bool) :
    (eqV x y z : Vtx K L).eval a = if a x = a y ∧ a y = a z then 1 else 0 := rfl
@[simp] theorem falseV_eval (l : L) (a : L → Bool) :
    (falseV l : Vtx K L).eval a = if a l = false then 1 else 0 := rfl
@[simp] theorem pinV_eval (l : L) (a : L → Bool) :
    (pinV l : Vtx K L).eval a = if a l = true then 1 else 0 := rfl
@[simp] theorem gateV_eval (op : GateOp) (k : ℕ) (x y z : L) (a : L → Bool) :
    (gateV op k x y z : Vtx K L).eval a = if a z = op.eval ([a x, a y].take k) then 1 else 0 := rfl
@[simp] theorem zeroV_eval (a : L → Bool) : (zeroV : Vtx K L).eval a = 0 := rfl

@[simp] theorem vlabels_closerV (l : L) : vlabels [(closerV l : Vtx K L)] = [l] := rfl
@[simp] theorem vlabels_eqV (x y z : L) : vlabels [(eqV x y z : Vtx K L)] = [x, y, z] := rfl
@[simp] theorem vlabels_falseV (l : L) : vlabels [(falseV l : Vtx K L)] = [l] := rfl
@[simp] theorem vlabels_pinV (l : L) : vlabels [(pinV l : Vtx K L)] = [l] := rfl
@[simp] theorem vlabels_gateV (op : GateOp) (k : ℕ) (x y z : L) :
    vlabels [(gateV op k x y z : Vtx K L)] = [x, y, z] := rfl
@[simp] theorem vlabels_zeroV : vlabels [(zeroV : Vtx K L)] = [] := rfl

end Gadgets

/-! ## Operations on networks with exterior legs `Fin m` -/

section Ops
variable {K : Type} [CommSemiring K]

/-- `n` exterior legs, each closed by a constant-one table. -/
def init (n : ℕ) : Net K (Fin n) := ⟨0, List.ofFn (fun i => closerV (Sum.inl i))⟩

/-- Consume leg `a`: an equality vertex joins the old leg `a` (now internal) to a new last leg
(the copy) and to a new leg `a`. -/
def consume {m : ℕ} (net : Net K (Fin m)) (a : Fin m) : Net K (Fin (m + 1)) :=
  net.extend 1 (fun e => if e = a then Sum.inr 0 else Sum.inl e.castSucc)
    [eqV (Sum.inr 0) (Sum.inl (Fin.last m)) (Sum.inl a.castSucc)]

/-- A new last leg carrying `false`. -/
def constSrc {m : ℕ} (net : Net K (Fin m)) : Net K (Fin (m + 1)) :=
  net.extend 0 (fun e => Sum.inl e.castSucc) [falseV (Sum.inl (Fin.last m))]

/-- Split the legs of `Fin (m + 2)`: the first `m` stay, the last two become internal. -/
def psi2 (m : ℕ) : Fin (m + 2) → Fin (m + 1) ⊕ Fin 2 :=
  Fin.addCases (motive := fun _ => Fin (m + 1) ⊕ Fin 2) (fun i => Sum.inl i.castSucc)
    (fun j => Sum.inr j)

/-- A gate vertex reading the last two legs (now internal); its output is the new last leg. -/
def gate2 {m : ℕ} (net : Net K (Fin (m + 2))) (op : GateOp) (k : ℕ) : Net K (Fin (m + 1)) :=
  net.extend 2 (psi2 m) [gateV op k (Sum.inr 0) (Sum.inr 1) (Sum.inl (Fin.last m))]

/-- Split the legs of `Fin (m + 1)`: the first `m` stay, the last becomes internal. -/
def lastSplit (m : ℕ) : Fin (m + 1) → Fin m ⊕ Fin 1 :=
  Fin.lastCases (motive := fun _ => Fin m ⊕ Fin 1) (Sum.inr 0) (fun i => Sum.inl i)

/-- Pin the last leg to `true`. -/
def pinLast {m : ℕ} (net : Net K (Fin (m + 1))) : Net K (Fin m) :=
  net.extend 1 (lastSplit m) [pinV (Sum.inr 0)]

/-- Close (sum out) the last leg. -/
def closeLast {m : ℕ} (net : Net K (Fin (m + 1))) : Net K (Fin m) :=
  net.extend 1 (lastSplit m) [closerV (Sum.inr 0)]

/-- Multiply by an arity-0 table `0`. -/
def zeroOut {m : ℕ} (net : Net K (Fin m)) : Net K (Fin m) :=
  net.extend 0 Sum.inl [zeroV]

theorem sum_fin1 {M : Type} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    ∑ τ, f τ = f (fun _ => true) + f (fun _ => false) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b))]
  · exact Fintype.sum_bool _
  · intro τ
    congr 1
    funext i
    rw [Subsingleton.elim i default]
    rfl

theorem value_init (n : ℕ) (x : Fin n → Bool) : (init n : Net K (Fin n)).value x = 1 := by
  show ∑ σ : Fin 0 → Bool, ((List.ofFn (fun i => (closerV (Sum.inl i) : Vtx K (Fin n ⊕ Fin 0)))).map
    (fun v => v.eval (Sum.elim x σ))).prod = 1
  rw [Fintype.sum_unique]
  simp [List.map_ofFn, Function.comp_def]

theorem sum_bool_single (F : Bool → K) (c d : Bool) :
    F true * (if true = c ∧ c = d then 1 else 0) + F false * (if false = c ∧ c = d then 1 else 0)
      = F d * (if c = d then 1 else 0) := by
  cases c <;> cases d <;> simp

theorem value_consume {m : ℕ} (net : Net K (Fin m)) (a : Fin m) (y : Fin (m + 1) → Bool) :
    (consume net a).value y =
      net.value (fun i => y i.castSucc) * (if y (Fin.last m) = y a.castSucc then 1 else 0) := by
  rw [consume, Net.value_extend, sum_fin1]
  have hf : ∀ b : Bool, (fun e : Fin m => Sum.elim y (fun _ : Fin 1 => b)
      (if e = a then Sum.inr 0 else Sum.inl e.castSucc)) =
      fun e => if e = a then b else y e.castSucc := by
    intro b; funext e; split_ifs <;> rfl
  simp only [hf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, eqV_eval]
  have hy : (fun e : Fin m => if e = a then y a.castSucc else y e.castSucc) =
      fun e => y e.castSucc := by
    funext e; split_ifs with h <;> simp [h]
  have key := sum_bool_single (fun b => net.value (fun e => if e = a then b else y e.castSucc))
    (y (Fin.last m)) (y a.castSucc)
  rw [hy] at key
  exact key

theorem value_constSrc {m : ℕ} (net : Net K (Fin m)) (y : Fin (m + 1) → Bool) :
    (constSrc net).value y =
      net.value (fun i => y i.castSucc) * (if y (Fin.last m) = false then 1 else 0) := by
  rw [constSrc, Net.value_extend, Fintype.sum_unique]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem value_gate2 {m : ℕ} (net : Net K (Fin (m + 2))) (op : GateOp) (k : ℕ)
    (y : Fin (m + 1) → Bool) :
    (gate2 net op k).value y = ∑ c : Fin 2 → Bool,
      net.value (Fin.append (fun i : Fin m => y i.castSucc) c) *
        (if y (Fin.last m) = op.eval ([c 0, c 1].take k) then 1 else 0) := by
  rw [gate2, Net.value_extend]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hf : (fun e : Fin (m + 2) => Sum.elim y c (psi2 m e)) =
      Fin.append (fun i : Fin m => y i.castSucc) c := by
    funext e
    induction e using Fin.addCases with
    | left i => simp [psi2, Fin.append_left]
    | right j => simp [psi2, Fin.append_right]
  rw [hf]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem lastSplit_elim {m : ℕ} (x : Fin m → Bool) (b : Bool) :
    (fun e : Fin (m + 1) => Sum.elim x (fun _ : Fin 1 => b) (lastSplit m e)) = Fin.snoc x b := by
  funext e
  induction e using Fin.lastCases with
  | last => simp [lastSplit]
  | cast i => simp [lastSplit]

theorem value_pinLast {m : ℕ} (net : Net K (Fin (m + 1))) (x : Fin m → Bool) :
    (pinLast net).value x = net.value (Fin.snoc x true) := by
  rw [pinLast, Net.value_extend, sum_fin1, lastSplit_elim, lastSplit_elim]
  simp

theorem value_closeLast {m : ℕ} (net : Net K (Fin (m + 1))) (x : Fin m → Bool) :
    (closeLast net).value x = ∑ b : Bool, net.value (Fin.snoc x b) := by
  rw [closeLast, Net.value_extend, sum_fin1, lastSplit_elim, lastSplit_elim, Fintype.sum_bool]
  simp

theorem value_zeroOut {m : ℕ} (net : Net K (Fin m)) (x : Fin m → Bool) :
    (zeroOut net).value x = 0 := by
  rw [zeroOut, Net.value_extend]
  simp

end Ops

/-! ## Well-formedness, trivalence and size of the operations -/

section OpsWF
variable {K : Type} [CommSemiring K]

theorem wf_init (n : ℕ) : (init n : Net K (Fin n)).WF := by
  have hl : (init n : Net K (Fin n)).labels = List.ofFn (fun i : Fin n => (Sum.inl i : Fin n ⊕ Fin 0)) := by
    show vlabels (List.ofFn fun i => (closerV (Sum.inl i) : Vtx K (Fin n ⊕ Fin 0))) = _
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      show [(Sum.inl 0 : Fin (k + 1) ⊕ Fin 0)] ++ vlabels _ = _
      have := ih
      simp only [List.singleton_append, List.cons.injEq, true_and]
      have e1 : vlabels (List.ofFn fun i : Fin k => (closerV (Sum.inl i.succ) : Vtx K (Fin (k + 1) ⊕ Fin 0)))
          = (vlabels (List.ofFn fun i : Fin k => (closerV (Sum.inl i) : Vtx K (Fin k ⊕ Fin 0)))).map
              (Sum.map Fin.succ (fun j => j)) := by
        rw [← vlabels_map]
        congr 1
        rw [List.map_ofFn]
        rfl
      rw [e1, ih, List.map_ofFn]
      rfl
  constructor
  · intro e
    show List.count (Sum.inl e : Fin n ⊕ Fin 0) (init n : Net K (Fin n)).labels = 1
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp359/lean/SP359All.lean · wm__gh_jkivilin_065d9ebb_2
    rw [hl]
    apply List.count_eq_one_of_mem
    · exact List.nodup_ofFn.2 Sum.inl_injective
    · exact List.mem_ofFn.2 ⟨e, rfl⟩
  · intro i; exact i.elim0

private theorem wm__gh_jkivilin_065d9ebb_2 : True := trivial

theorem trivalent_init (n : ℕ) : (init n : Net K (Fin n)).Trivalent := by
  show ∀ v ∈ List.ofFn (fun i : Fin n => (closerV (Sum.inl i) : Vtx K (Fin n ⊕ Fin 0))),
    v.arity ≤ 3
  intro v hv
  rw [List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  simp [closerV]

theorem wf_consume {m : ℕ} (net : Net K (Fin m)) (h : net.WF) (a : Fin m) : (consume net a).WF := by
  apply Net.wf_extend net h
  · intro e1 e2 he
    by_cases h1 : e1 = a <;> by_cases h2 : e2 = a <;> simp only [h1, h2, ite_true, ite_false] at he
    · rw [h1, h2]
    · simp at he
    · simp at he
    · simpa using he
  · intro e e' he
    by_cases hea : e = a
    · simp [hea] at he
    · simp only [hea, ite_false, Sum.inl.injEq] at he
      subst he
      simp [(Fin.castSucc_ne_last e).symm, Ne.symm hea]
  · intro e' he
    induction e' using Fin.lastCases with
    | last => simp
    | cast b =>
      have hb : b = a := by
        by_contra hb
        exact he b (by simp [hb])
      subst hb
      simp [(Fin.castSucc_ne_last b).symm]
  · intro e j _
    rw [Fin.fin_one_eq_zero j]
    simp
  · intro j hj
    exact absurd (by rw [Fin.fin_one_eq_zero j]; simp) (hj a)

theorem wf_constSrc {m : ℕ} (net : Net K (Fin m)) (h : net.WF) : (constSrc net).WF := by
  apply Net.wf_extend net h
  · intro e1 e2 he
    simpa using he
  · intro e e' he
    simp only [Sum.inl.injEq] at he
    subst he
    simp [(Fin.castSucc_ne_last e).symm]
  · intro e' he
    induction e' using Fin.lastCases with
    | last => simp
    | cast b => exact absurd rfl (he b)
  · intro _ j; exact j.elim0
  · intro j; exact j.elim0

theorem wf_gate2 {m : ℕ} (net : Net K (Fin (m + 2))) (h : net.WF) (op : GateOp) (k : ℕ) :
    (gate2 net op k).WF := by
  apply Net.wf_extend net h
  · intro e1 e2 he
    induction e1 using Fin.addCases with
    | left i1 =>
      induction e2 using Fin.addCases with
      | left i2 => simp [psi2] at he; rw [he]
      | right j2 => simp [psi2] at he
    | right j1 =>
      induction e2 using Fin.addCases with
      | left i2 => simp [psi2] at he
      | right j2 => simp [psi2] at he; rw [he]
  · intro e e' he
    induction e using Fin.addCases with
    | left i =>
      simp only [psi2, Fin.addCases_left, Sum.inl.injEq] at he
      subst he
      simp [(Fin.castSucc_ne_last i).symm]
    | right j => simp [psi2] at he
  · intro e' he
    induction e' using Fin.lastCases with
    | last => simp
    | cast b => exact absurd (by simp [psi2]) (he (Fin.castAdd 2 b))
  · intro e j _
    fin_cases j <;> simp
  · intro j hj
    exact absurd (by simp [psi2]) (hj (Fin.natAdd m j))

theorem lastSplit_injective (m : ℕ) : Function.Injective (lastSplit m) := by
  intro e1 e2 he
  induction e1 using Fin.lastCases with
  | last =>
    induction e2 using Fin.lastCases with
    | last => rfl
    | cast i2 => simp [lastSplit] at he
  | cast i1 =>
    induction e2 using Fin.lastCases with
    | last => simp [lastSplit] at he
    | cast i2 => simp [lastSplit] at he; rw [he]

omit [CommSemiring K] in
theorem wf_lastSplit_new {m : ℕ} (net : Net K (Fin (m + 1))) (h : net.WF) (v : Vtx K (Fin m ⊕ Fin 1))
    (hv : vlabels [v] = [Sum.inr 0]) : (net.extend 1 (lastSplit m) [v]).WF := by
  apply Net.wf_extend net h _ _ _ (lastSplit_injective m)
  · intro _ e' _
    rw [hv]; simp
  · intro e' he
    exact absurd (by simp [lastSplit]) (he e'.castSucc)
  · intro _ j _
    rw [hv, Fin.fin_one_eq_zero j]; simp
  · intro j hj
    exact absurd (by rw [Fin.fin_one_eq_zero j]; simp [lastSplit]) (hj (Fin.last m))

theorem wf_pinLast {m : ℕ} (net : Net K (Fin (m + 1))) (h : net.WF) : (pinLast net).WF :=
  wf_lastSplit_new net h _ rfl

theorem wf_closeLast {m : ℕ} (net : Net K (Fin (m + 1))) (h : net.WF) : (closeLast net).WF :=
  wf_lastSplit_new net h _ rfl

theorem wf_zeroOut {m : ℕ} (net : Net K (Fin m)) (h : net.WF) : (zeroOut net).WF := by
  apply Net.wf_extend net h _ _ _ Sum.inl_injective
  · intro _ _ _; simp
  · intro e' he; exact absurd rfl (he e')
  · intro _ j; exact j.elim0
  · intro j; exact j.elim0

theorem size_consume {m : ℕ} (net : Net K (Fin m)) (a : Fin m) :
    (consume net a).verts.length = net.verts.length + 1 ∧ (consume net a).W = net.W + 1 := by
  simp [consume, Net.extend]

theorem size_constSrc {m : ℕ} (net : Net K (Fin m)) :
    (constSrc net).verts.length = net.verts.length + 1 ∧ (constSrc net).W = net.W := by
  simp [constSrc, Net.extend]

theorem size_gate2 {m : ℕ} (net : Net K (Fin (m + 2))) (op : GateOp) (k : ℕ) :
    (gate2 net op k).verts.length = net.verts.length + 1 ∧ (gate2 net op k).W = net.W + 2 := by
  simp [gate2, Net.extend]

theorem size_pinLast {m : ℕ} (net : Net K (Fin (m + 1))) :
    (pinLast net).verts.length = net.verts.length + 1 ∧ (pinLast net).W = net.W + 1 := by
  simp [pinLast, Net.extend]

theorem size_closeLast {m : ℕ} (net : Net K (Fin (m + 1))) :
    (closeLast net).verts.length = net.verts.length + 1 ∧ (closeLast net).W = net.W + 1 := by
  simp [closeLast, Net.extend]

theorem size_zeroOut {m : ℕ} (net : Net K (Fin m)) :
    (zeroOut net).verts.length = net.verts.length + 1 ∧ (zeroOut net).W = net.W := by
  simp [zeroOut, Net.extend]

theorem trivalent_consume {m : ℕ} (net : Net K (Fin m)) (h : net.Trivalent) (a : Fin m) :
    (consume net a).Trivalent :=
  Net.trivalent_extend net h _ _ _ (by simp [eqV])

theorem trivalent_constSrc {m : ℕ} (net : Net K (Fin m)) (h : net.Trivalent) :
    (constSrc net).Trivalent :=
  Net.trivalent_extend net h _ _ _ (by simp [falseV])

theorem trivalent_gate2 {m : ℕ} (net : Net K (Fin (m + 2))) (h : net.Trivalent) (op : GateOp)
    (k : ℕ) : (gate2 net op k).Trivalent :=
  Net.trivalent_extend net h _ _ _ (by simp [gateV])

theorem trivalent_pinLast {m : ℕ} (net : Net K (Fin (m + 1))) (h : net.Trivalent) :
    (pinLast net).Trivalent :=
  Net.trivalent_extend net h _ _ _ (by simp [pinV])

theorem trivalent_closeLast {m : ℕ} (net : Net K (Fin (m + 1))) (h : net.Trivalent) :
    (closeLast net).Trivalent :=
  Net.trivalent_extend net h _ _ _ (by simp [closerV])

theorem trivalent_zeroOut {m : ℕ} (net : Net K (Fin m)) (h : net.Trivalent) :
    (zeroOut net).Trivalent :=
  Net.trivalent_extend net h _ _ _ (by simp [zeroV])

end OpsWF

/-! ## Lemma 7.15: the network of a circuit, built gate by gate

Invariant: after `j` gates the network has one open exterior leg per wire `0, ..., n + j - 1`
(input `i` is leg `i`), and its value at `y` is `1` if `y` is consistent with the gates (each gate
leg carries its gate's value on the legs it reads) and `0` otherwise. A gate reading wire `a`
consumes leg `a` through an equality vertex; a reference to a wire that does not exist yet reads
`false` (hub convention) and is fed by a `(1, 0)` vertex. At the end the output wire is consumed
once more and pinned to `true`, and the gate legs are closed; the input legs stay exterior. -/

section Build
variable {K : Type} [CommSemiring K]

/-- The hub's reading convention for a wire list `z` of length `q`: wire `i`, or `false` if it
does not exist. -/
def rd {q : ℕ} (z : Fin q → Bool) (i : ℕ) : Bool := if h : i < q then z ⟨i, h⟩ else false

theorem getD_ofFn_eq_rd {q : ℕ} (z : Fin q → Bool) (i : ℕ) :
    (List.ofFn z).getD i false = rd z i := by
  unfold rd
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default]
    simp only [List.length_ofFn]
    omega

/-- Wire `i` among the first `m` legs of `y`, or `false`. -/
def rdm (m : ℕ) {q : ℕ} (y : Fin q → Bool) (i : ℕ) : Bool :=
  if h : i < m ∧ i < q then y ⟨i, h.2⟩ else false

/-- One input slot of a gate: consume wire `i` if it exists (`i < m`), else a `false` leg. -/
def slot {p : ℕ} (net : Net K (Fin p)) (m : ℕ) (hm : m ≤ p) (i : ℕ) : Net K (Fin (p + 1)) :=
  if h : i < m then consume net ⟨i, by omega⟩ else constSrc net

theorem value_slot {p : ℕ} (net : Net K (Fin p)) (m : ℕ) (hm : m ≤ p) (i : ℕ)
    (y : Fin (p + 1) → Bool) :
    (slot net m hm i).value y =
      net.value (fun r => y r.castSucc) * (if y (Fin.last p) = rdm m y i then 1 else 0) := by
  unfold slot rdm
  by_cases h : i < m
  · rw [difPos h, value_consume, difPos ⟨h, by omega⟩]
    rfl
  · rw [difNeg h, value_constSrc, difNeg (fun h' => h h'.1)]

theorem wf_slot {p : ℕ} (net : Net K (Fin p)) (h : net.WF) (m : ℕ) (hm : m ≤ p) (i : ℕ) :
    (slot net m hm i).WF := by
  unfold slot
  split_ifs
  · exact wf_consume net h _
  · exact wf_constSrc net h

theorem trivalent_slot {p : ℕ} (net : Net K (Fin p)) (h : net.Trivalent) (m : ℕ) (hm : m ≤ p)
    (i : ℕ) : (slot net m hm i).Trivalent := by
  unfold slot
  split_ifs
  · exact trivalent_consume net h _
  · exact trivalent_constSrc net h

theorem size_slot {p : ℕ} (net : Net K (Fin p)) (m : ℕ) (hm : m ≤ p) (i : ℕ) :
    (slot net m hm i).verts.length = net.verts.length + 1 ∧ (slot net m hm i).W ≤ net.W + 1 := by
  unfold slot
  by_cases h : i < m
  · rw [difPos h]; obtain ⟨a, b⟩ := size_consume net ⟨i, by omega⟩; omega
  · rw [difNeg h]; obtain ⟨a, b⟩ := size_constSrc net; omega

/-- One gate: two input slots, then the gate vertex. Only the first `g.inputs.length` slots are
read by the gate table. -/
def gateStep {m : ℕ} (net : Net K (Fin m)) (g : Gate) : Net K (Fin (m + 1)) :=
  gate2 (slot (slot net m le_rfl (g.inputs.getD 0 m)) m (Nat.le_succ m) (g.inputs.getD 1 m))
    g.op g.inputs.length

theorem take2_map (ins : List ℕ) (f : ℕ → Bool) (d : ℕ) (h : ins.length ≤ 2) :
    [f (ins.getD 0 d), f (ins.getD 1 d)].take ins.length = ins.map f := by
  match ins, h with
  | [], _ => rfl
  | [_], _ => rfl
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp359/lean/SP359All.lean · wm__gh_jkivilin_065d9ebb_3
  | [_, _], _ => rfl
  | _ :: _ :: _ :: _, h => simp at h

section AppendTwo
variable {m : ℕ} (u : Fin m → Bool) (c : Fin 2 → Bool)

private theorem wm__gh_jkivilin_065d9ebb_3 : True := trivial

theorem append2_cs_cs (r : Fin m) : (Fin.append u c : Fin (m + 2) → Bool) r.castSucc.castSucc = u r := by
  have : (r.castSucc.castSucc : Fin (m + 2)) = Fin.castAdd 2 r := Fin.ext rfl
  rw [this, Fin.append_left]

theorem append2_cs_last : (Fin.append u c : Fin (m + 2) → Bool) (Fin.last m).castSucc = c 0 := by
  have : ((Fin.last m).castSucc : Fin (m + 2)) = Fin.natAdd m (0 : Fin 2) := Fin.ext (by simp)
  rw [this, Fin.append_right]

theorem append2_last : (Fin.append u c : Fin (m + 2) → Bool) (Fin.last (m + 1)) = c 1 := by
  have : (Fin.last (m + 1) : Fin (m + 2)) = Fin.natAdd m (1 : Fin 2) := Fin.ext (by simp)
  rw [this, Fin.append_right]

theorem rdm_append2 (i : ℕ) : rdm m (Fin.append u c) i = rd u i := by
  unfold rdm rd
  by_cases h : i < m
  · rw [difPos ⟨h, by omega⟩, difPos h]
    have : (⟨i, by omega⟩ : Fin (m + 2)) = Fin.castAdd 2 ⟨i, h⟩ := Fin.ext rfl
    rw [this, Fin.append_left]
  · rw [difNeg (fun h' => h h'.1), difNeg h]

theorem rdm_append2_cs (i : ℕ) :
    rdm m (fun r : Fin (m + 1) => (Fin.append u c : Fin (m + 2) → Bool) r.castSucc) i = rd u i := by
  unfold rdm rd
  by_cases h : i < m
  · rw [difPos ⟨h, by omega⟩, difPos h]
    have : ((⟨i, by omega⟩ : Fin (m + 1)).castSucc : Fin (m + 2)) = Fin.castAdd 2 ⟨i, h⟩ :=
      Fin.ext rfl
    simp only
    rw [this, Fin.append_left]
  · rw [difNeg (fun h' => h h'.1), difNeg h]

end AppendTwo

theorem value_gateStep {m : ℕ} (net : Net K (Fin m)) (g : Gate) (hg : g.inputs.length ≤ 2)
    (y : Fin (m + 1) → Bool) :
    (gateStep net g).value y = net.value (fun i => y i.castSucc) *
      (if y (Fin.last m) = g.op.eval (g.inputs.map (rd (fun i => y i.castSucc))) then 1 else 0) := by
  rw [gateStep, value_gate2]
  set u : Fin m → Bool := fun i => y i.castSucc with hu
  set r0 := g.inputs.getD 0 m
  set r1 := g.inputs.getD 1 m
  have hterm : ∀ c : Fin 2 → Bool,
      (slot (slot net m le_rfl r0) m (Nat.le_succ m) r1).value (Fin.append u c : Fin (m + 2) → Bool) =
        net.value u * (if c 0 = rd u r0 then 1 else 0) * (if c 1 = rd u r1 then 1 else 0) := by
    intro c
    rw [value_slot, value_slot]
    have e1 : (fun r : Fin m => (fun r' : Fin (m + 1) =>
        (Fin.append u c : Fin (m + 2) → Bool) r'.castSucc) r.castSucc) = u := by
      funext r; exact append2_cs_cs u c r
    simp only [e1, append2_cs_last, append2_last, rdm_append2, rdm_append2_cs]
  simp only [hterm]
  rw [Fintype.sum_eq_single ![rd u r0, rd u r1]]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_true,
      mul_one]
    rw [take2_map g.inputs (rd u) m hg]
  · intro c hc
    have : ¬ (c 0 = rd u r0 ∧ c 1 = rd u r1) := by
      rintro ⟨h0, h1⟩
      apply hc
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    by_cases h0 : c 0 = rd u r0
    · have h1 : ¬ c 1 = rd u r1 := fun h1 => this ⟨h0, h1⟩
      simp [h1]
    · simp [h0]

theorem wf_gateStep {m : ℕ} (net : Net K (Fin m)) (h : net.WF) (g : Gate) :
    (gateStep net g).WF :=
  wf_gate2 _ (wf_slot _ (wf_slot _ h _ _ _) _ _ _) _ _

theorem trivalent_gateStep {m : ℕ} (net : Net K (Fin m)) (h : net.Trivalent) (g : Gate) :
    (gateStep net g).Trivalent :=
  trivalent_gate2 _ (trivalent_slot _ (trivalent_slot _ h _ _ _) _ _ _) _ _

theorem size_gateStep {m : ℕ} (net : Net K (Fin m)) (g : Gate) :
    (gateStep net g).verts.length = net.verts.length + 3 ∧ (gateStep net g).W ≤ net.W + 4 := by
  obtain ⟨a1, b1⟩ := size_slot net m le_rfl (g.inputs.getD 0 m)
  obtain ⟨a2, b2⟩ := size_slot (slot net m le_rfl (g.inputs.getD 0 m)) m (Nat.le_succ m)
    (g.inputs.getD 1 m)
  obtain ⟨a3, b3⟩ := size_gate2 (slot (slot net m le_rfl (g.inputs.getD 0 m)) m (Nat.le_succ m)
    (g.inputs.getD 1 m)) g.op g.inputs.length
  rw [gateStep, a3, b3]
  omega

/-- A placeholder gate for indices past the end (never used for `j < size`). -/
def gdef : Gate := ⟨GateOp.and, []⟩

/-- The network after the first `j` gates; exterior legs = wires `0, ..., n + j - 1`. -/
def stage (C : Circuit) (n : ℕ) : (j : ℕ) → Net K (Fin (n + j))
  | 0 => init n
  | j + 1 => gateStep (stage C n j) (C.gates.getD j gdef)

/-- Consistency of an assignment `y` of the wires `0, ..., n + j - 1` with the first `j`
gates. -/
def consB (C : Circuit) (n : ℕ) : (j : ℕ) → (Fin (n + j) → Bool) → Bool
  | 0, _ => true
  | j + 1, y => consB C n j (fun i => y i.castSucc) &&
      (y (Fin.last (n + j)) == (C.gates.getD j gdef).op.eval
        ((C.gates.getD j gdef).inputs.map (rd (fun i => y i.castSucc))))

theorem getD_inputs_le (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (j : ℕ) :
    (C.gates.getD j gdef).inputs.length ≤ 2 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : C.gates[j]? with
  | none => simp [gdef]
  | some g => simpa using hC g (List.mem_of_getElem? h)

theorem value_stage (C : Circuit) (n : ℕ) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∀ (j : ℕ) (y : Fin (n + j) → Bool),
      (stage C n j : Net K (Fin (n + j))).value y = if consB C n j y = true then 1 else 0
  | 0, y => by simp [stage, consB, value_init]
  | j + 1, y => by
    rw [stage, value_gateStep _ _ (getD_inputs_le C hC j), value_stage C n hC j]
    simp only [consB, Bool.and_eq_true, beq_iff_eq]
    split_ifs <;> simp_all

theorem wf_stage (C : Circuit) (n : ℕ) : ∀ j, (stage C n j : Net K (Fin (n + j))).WF
  | 0 => wf_init n
  | j + 1 => wf_gateStep _ (wf_stage C n j) _

theorem trivalent_stage (C : Circuit) (n : ℕ) : ∀ j, (stage C n j : Net K (Fin (n + j))).Trivalent
  | 0 => trivalent_init n
  | j + 1 => trivalent_gateStep _ (trivalent_stage C n j) _

theorem size_stage (C : Circuit) (n : ℕ) : ∀ j,
    (stage C n j : Net K (Fin (n + j))).verts.length = n + 3 * j ∧
      (stage C n j : Net K (Fin (n + j))).W ≤ 4 * j
  | 0 => by simp [stage, init]
  | j + 1 => by
    obtain ⟨a, b⟩ := size_stage C n j
    obtain ⟨c, d⟩ := size_gateStep (stage C n j : Net K (Fin (n + j))) (C.gates.getD j gdef)
    simp only [stage]
    omega

theorem take_succ_getD (l : List Gate) (j : ℕ) (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j gdef] := by
  rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl

theorem consB_iff (C : Circuit) (n : ℕ) : ∀ j, j ≤ C.gates.length → ∀ y : Fin (n + j) → Bool,
    consB C n j y = true ↔
      List.ofFn y = wiresFrom (C.gates.take j) (List.ofFn (fun i : Fin n => y (Fin.castAdd j i)))
  | 0, _, y => by simp [consB, wiresFrom]
  | j + 1, hj, y => by
    have ih := consB_iff C n j (by omega) (fun i => y i.castSucc)
    rw [take_succ_getD _ _ (by omega), wiresFrom_append]
    set g := C.gates.getD j gdef
    have hx : (fun i : Fin n => y (Fin.castAdd (j + 1) i)) =
        (fun i : Fin n => y (Fin.castAdd j i).castSucc) := rfl
    rw [hx]
    set W := wiresFrom (C.gates.take j) (List.ofFn fun i : Fin n => y (Fin.castAdd j i).castSucc)
      with hW
    have hWl : W.length = n + j := by
      rw [hW, length_wiresFrom, List.length_ofFn, List.length_take]
      omega
    have hstep : wiresFrom [g] W = W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)] := rfl
    have hsplit : List.ofFn y = List.ofFn (fun i : Fin (n + j) => y i.castSucc) ++
        [y (Fin.last (n + j))] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have hcons : consB C n (j + 1) y = true ↔ consB C n j (fun i => y i.castSucc) = true ∧
        y (Fin.last (n + j)) = g.op.eval (g.inputs.map (rd (fun i => y i.castSucc))) := by
      show (consB C n j (fun i => y i.castSucc) && (y (Fin.last (n + j)) == g.op.eval
        (g.inputs.map (rd (fun i => y i.castSucc))))) = true ↔ _
      simp
    have hl : (List.ofFn fun i : Fin (n + j) => y i.castSucc).length = W.length := by
      rw [List.length_ofFn, hWl]
    rw [hcons, ih, hstep, hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      have hr : rd (fun i : Fin (n + j) => y i.castSucc) = fun i => W.getD i false := by
        rw [← h1]; funext i; exact (getD_ofFn_eq_rd _ i).symm
      rw [h1, h2]
      exact congrArg (fun f => W ++ [g.op.eval (g.inputs.map f)]) hr
    · intro h
      obtain ⟨h1, h2⟩ := List.append_inj h hl
      have hr : rd (fun i : Fin (n + j) => y i.castSucc) = fun i => W.getD i false := by
        rw [← h1]; funext i; exact (getD_ofFn_eq_rd _ i).symm
      refine ⟨h1, ?_⟩
      exact (List.singleton_inj.1 h2).trans
        (congrArg (fun f => g.op.eval (g.inputs.map f)) hr.symm)

/-- Close the last `k` legs. -/
def closeAll {n : ℕ} : (k : ℕ) → Net K (Fin (n + k)) → Net K (Fin n)
  | 0, net => net
  | k + 1, net => closeAll k (closeLast net)

theorem value_closeAll {n : ℕ} : ∀ (k : ℕ) (net : Net K (Fin (n + k))) (x : Fin n → Bool),
    (closeAll k net).value x = ∑ z : Fin k → Bool, net.value (Fin.append x z)
  | 0, net, x => by
    rw [Fintype.sum_unique]
    show net.value x = _
    congr 1
    funext i
    exact (Fin.append_left x _ i).symm
  | k + 1, net, x => by
    rw [closeAll, value_closeAll k]
    simp only [value_closeLast]
    rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp [Fin.snocEquiv, Fin.append_snoc]

theorem wf_closeAll {n : ℕ} : ∀ (k : ℕ) (net : Net K (Fin (n + k))), net.WF → (closeAll k net).WF
  | 0, _, h => h
  | k + 1, net, h => wf_closeAll k _ (wf_closeLast net h)

theorem trivalent_closeAll {n : ℕ} : ∀ (k : ℕ) (net : Net K (Fin (n + k))), net.Trivalent →
    (closeAll k net).Trivalent
  | 0, _, h => h
  | k + 1, net, h => trivalent_closeAll k _ (trivalent_closeLast net h)

theorem size_closeAll {n : ℕ} : ∀ (k : ℕ) (net : Net K (Fin (n + k))),
    (closeAll k net).verts.length = net.verts.length + k ∧ (closeAll k net).W = net.W + k
  | 0, _ => by simp [closeAll]
  | k + 1, net => by
    obtain ⟨a, b⟩ := size_closeAll k (closeLast net)
    obtain ⟨c, d⟩ := size_closeLast net
    rw [closeAll, a, b, c, d]
    omega

/-- Pin the output: consume the output wire and pin the copy to `true`; an output index past the
last wire reads `false` (hub convention), so then the network is multiplied by `0`. -/
def outNet (C : Circuit) (n : ℕ) : Net K (Fin (n + C.gates.length)) :=
  if h : C.output < n + C.gates.length then
    pinLast (consume (stage C n C.gates.length) ⟨C.output, h⟩)
  else zeroOut (stage C n C.gates.length)

theorem value_outNet (C : Circuit) (n : ℕ) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (y : Fin (n + C.gates.length) → Bool) :
    (outNet C n : Net K _).value y =
      if consB C n C.gates.length y = true ∧ rd y C.output = true then 1 else 0 := by
  unfold outNet rd
  by_cases h : C.output < n + C.gates.length
  · rw [difPos h, difPos h, value_pinLast, value_consume, value_stage C n hC]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    by_cases h1 : consB C n C.gates.length y = true <;>
      by_cases h2 : y ⟨C.output, h⟩ = true <;> simp [h1, h2]
  · rw [difNeg h, difNeg h, value_zeroOut]
    simp

theorem wf_outNet (C : Circuit) (n : ℕ) : (outNet C n : Net K _).WF := by
  unfold outNet
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp359/lean/SP359All.lean · wm__gh_jkivilin_065d9ebb_4
  split_ifs
  · exact wf_pinLast _ (wf_consume _ (wf_stage C n _) _)
  · exact wf_zeroOut _ (wf_stage C n _)

private theorem wm__gh_jkivilin_065d9ebb_4 : True := trivial

theorem trivalent_outNet (C : Circuit) (n : ℕ) : (outNet C n : Net K _).Trivalent := by
  unfold outNet
  split_ifs
  · exact trivalent_pinLast _ (trivalent_consume _ (trivalent_stage C n _) _)
  · exact trivalent_zeroOut _ (trivalent_stage C n _)

theorem size_outNet (C : Circuit) (n : ℕ) :
    (outNet C n : Net K _).verts.length ≤ n + 3 * C.gates.length + 2 ∧
      (outNet C n : Net K _).W ≤ 4 * C.gates.length + 2 := by
  obtain ⟨a, b⟩ := size_stage (K := K) C n C.gates.length
  unfold outNet
  by_cases h : C.output < n + C.gates.length
  · rw [difPos h]
    obtain ⟨c, d⟩ := size_pinLast (consume (stage C n C.gates.length : Net K _) ⟨C.output, h⟩)
    obtain ⟨e, f⟩ := size_consume (stage C n C.gates.length : Net K _) ⟨C.output, h⟩
    omega
  · rw [difNeg h]
    obtain ⟨c, d⟩ := size_zeroOut (stage C n C.gates.length : Net K _)
    omega

/-- The network of Lemma 7.15 for the circuit `C` on `n` inputs. -/
def circNet (C : Circuit) (n : ℕ) : Net K (Fin n) := closeAll C.gates.length (outNet C n)

theorem value_circNet (C : Circuit) (n : ℕ) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (x : Fin n → Bool) :
    (circNet C n : Net K (Fin n)).value x = if C.eval (List.ofFn x) = true then 1 else 0 := by
  rw [circNet, value_closeAll]
  simp only [value_outNet C n hC]
  obtain ⟨t, ht, htl⟩ := wiresFrom_prefix C.gates (List.ofFn x)
  have hev : C.eval (List.ofFn x) = (List.ofFn x ++ t).getD C.output false := by
    rw [Circuit.eval, wires_eq, ht]
  -- the consistent assignment of the gate legs
  have key : ∀ z : Fin C.gates.length → Bool,
      consB C n C.gates.length (Fin.append x z) = true ↔ List.ofFn z = t := by
    intro z
    rw [consB_iff C n _ le_rfl, List.take_length]
    have hx : (fun i : Fin n => Fin.append x z (Fin.castAdd C.gates.length i)) = x := by
      funext i; exact Fin.append_left x z i
    rw [hx, ht, List.ofFn_fin_append]
    simp
  set z0 : Fin C.gates.length → Bool := fun g => t.getD g false
  have hz0 : List.ofFn z0 = t := by
    apply List.ext_getElem
    · simp [htl]
    · intro i h1 h2
      simp [z0, List.getD_eq_getElem?_getD, h2]
  rw [Fintype.sum_eq_single z0]
  · rw [if_congr (Iff.and ((key z0).trans (iff_of_true hz0 trivial)) Iff.rfl) rfl rfl]
    have : rd (Fin.append x z0) C.output = C.eval (List.ofFn x) := by
      rw [← getD_ofFn_eq_rd, List.ofFn_fin_append, hz0, hev]
    rw [this]
    simp
  · intro z hz
    rw [ifNeg]
    rintro ⟨h1, _⟩
    apply hz
    have h := (key z).1 h1
    funext g
    have := congrArg (fun l => l.getD g false) h
    simp only [getD_ofFn_eq_rd] at this
    show z g = t.getD g false
    rw [← this]
    simp [rd]

theorem wf_circNet (C : Circuit) (n : ℕ) : (circNet C n : Net K (Fin n)).WF :=
  wf_closeAll _ _ (wf_outNet C n)

theorem trivalent_circNet (C : Circuit) (n : ℕ) : (circNet C n : Net K (Fin n)).Trivalent :=
  trivalent_closeAll _ _ (trivalent_outNet C n)

theorem volume_circNet (C : Circuit) (n : ℕ) :
    (circNet C n : Net K (Fin n)).volume ≤ 9 * C.size + 2 * n + 4 := by
  obtain ⟨a, b⟩ := size_outNet (K := K) C n
  obtain ⟨c, d⟩ := size_closeAll (K := K) C.gates.length (outNet C n)
  simp only [Net.volume, circNet, Fintype.card_fin, Circuit.size]
  omega

end Build

/-! ## T1: Lemma 7.15 on the hub type -/

/-- **T1 (Lemma 7.15).** Over every commutative semiring `K` (every finite field in particular):
a hub circuit on `n` inputs whose gates each read at most two wires (any `GateOp`) has an exact
trivalent bit network of volume at most `9 * size + 2 * n + 4` representing its truth table. -/
theorem lemma_7_15 {K : Type} [CommSemiring K] (C : Circuit) (n : ℕ)
    (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ net : Net K (Fin n), net.WF ∧ net.Trivalent ∧
      (∀ x, net.value x = if C.eval (List.ofFn x) = true then 1 else 0) ∧
      net.volume ≤ 9 * C.size + 2 * n + 4 :=
  ⟨circNet C n, wf_circNet C n, trivalent_circNet C n, value_circNet C n hC, volume_circNet C n⟩

/-! ## D3-D4: exact representation and volume over F_2 -/

/-- **D3.** `net` represents `f` exactly over F_2: at every `x` its value is the truth-tensor entry
`f x` read as `0` or `1` in `ZMod 2` (Zhou, Definition 7.14, entry by entry). -/
def Represents {N : ℕ} (net : Net (ZMod 2) (Fin N)) (f : (Fin N → Bool) → Bool) : Prop :=
  ∀ x, net.value x = if f x = true then 1 else 0

/-- **D4.** `vol_F2(T_f) ≤ v`: some well-formed trivalent bit network over F_2 represents `f`
exactly and has volume at most `v`. (`vol_F2(T_f) > r` is then `∀ v, VolLE f v → r < v`.) -/
def VolLE {N : ℕ} (f : (Fin N → Bool) → Bool) (v : ℕ) : Prop :=
  ∃ net : Net (ZMod 2) (Fin N), net.WF ∧ net.Trivalent ∧ Represents net f ∧ net.volume ≤ v

theorem VolLE.mono {N : ℕ} {f : (Fin N → Bool) → Bool} {v v' : ℕ} (h : VolLE f v)
    (hv : v ≤ v') : VolLE f v' := by
  obtain ⟨net, h1, h2, h3, h4⟩ := h
  exact ⟨net, h1, h2, h3, h4.trans hv⟩

theorem VolLE.congr {N : ℕ} {f g : (Fin N → Bool) → Bool} {v : ℕ} (h : VolLE f v)
    (hfg : ∀ x, f x = g x) : VolLE g v := by
  have : f = g := funext hfg
  exact this ▸ h

/-- The volume counts the `N` exterior wires, so no network of volume below `N` exists. -/
theorem VolLE.card_le {N : ℕ} {f : (Fin N → Bool) → Bool} {v : ℕ} (h : VolLE f v) : N ≤ v := by
  obtain ⟨net, _, _, _, h4⟩ := h
  simp only [Net.volume, Fintype.card_fin] at h4
  omega

/-- **T1** in the plan's form: a circuit on `n` inputs whose gates read at most two wires gives
`vol_F2 ≤ 9 * size + 2 * n + 4`. -/
theorem volLE_of_circuit (C : Circuit) (n : ℕ) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    VolLE (fun x : Fin n → Bool => C.eval (List.ofFn x)) (9 * C.size + 2 * n + 4) := by
  obtain ⟨net, h1, h2, h3, h4⟩ := lemma_7_15 (K := ZMod 2) C n hC
  exact ⟨net, h1, h2, h3, h4⟩

/-- **T1** with the constant of side project 357 (`10 s + 3 N + 5`). -/
theorem volLE_of_circuit' (C : Circuit) (n : ℕ) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    VolLE (fun x : Fin n → Bool => C.eval (List.ofFn x)) (10 * C.size + 3 * n + 5) :=
  (volLE_of_circuit C n hC).mono (by omega)

/-- **T1** for the circuits that `SIZE` counts (AND, OR, NOT, fan-in at most two). -/
theorem volLE_of_fanInTwo (C : Circuit) (n : ℕ) (hC : PEqualNP.MetaComplexity.FanInTwo C) :
    VolLE (fun x : Fin n → Bool => C.eval (List.ofFn x)) (9 * C.size + 2 * n + 4) :=
  volLE_of_circuit C n (fun g hg => (hC g hg).2)

/-- **T2.** If `vol_F2(T_f) ≤ v` fails, every circuit for `f` whose gates read at most two
wires has `9 * size + 2 * n + 4 > v` (so also `10 * size + 3 * n + 5 > v`). -/
theorem no_small_circuit {n : ℕ} (f : (Fin n → Bool) → Bool) (v : ℕ) (hv : ¬ VolLE f v)
    (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hf : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    v < 9 * C.size + 2 * n + 4 ∧ v < 10 * C.size + 3 * n + 5 := by
  have h9 : ¬ (9 * C.size + 2 * n + 4 ≤ v) := fun hle =>
    hv (((volLE_of_circuit C n hC).congr hf).mono hle)
  omega

/-! ## Renaming exterior legs: the volume does not depend on the order of the exterior bits -/

namespace Net
variable {K E E' : Type}

/-- Rename the exterior legs along an equivalence `e`. -/
def mapExt (net : Net K E) (e : E ≃ E') : Net K E' :=
  ⟨net.W, net.verts.map (Vtx.relabel (Sum.map e id))⟩

theorem value_mapExt [CommSemiring K] (net : Net K E) (e : E ≃ E') (x : E' → Bool) :
    (net.mapExt e).value x = net.value (fun i => x (e i)) := by
  unfold value mapExt
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp, Vtx.eval_relabel]
  congr 1
  funext l
  rcases l with i | j <;> rfl

theorem wf_mapExt [DecidableEq E] [DecidableEq E'] (net : Net K E) (e : E ≃ E') (h : net.WF) :
    (net.mapExt e).WF := by
  have hinj : Function.Injective (Sum.map e (id : Fin net.W → Fin net.W)) :=
    Sum.map_injective.2 ⟨e.injective, fun _ _ h => h⟩
  have hl : (net.mapExt e).labels = net.labels.map (Sum.map e id) := vlabels_map _ _
  constructor
  · intro e'
    show List.count (Sum.inl e' : E' ⊕ Fin net.W) (net.mapExt e).labels = 1
    rw [hl]
    have := List.count_map_of_injective net.labels _ hinj (Sum.inl (e.symm e'))
    simp only [Sum.map_inl, Equiv.apply_symm_apply] at this
    rw [this, h.1]
  · have key : ∀ j : Fin net.W,
        List.count (Sum.inr j : E' ⊕ Fin net.W) (net.labels.map (Sum.map e id)) = 2 := by
      intro j
      have := List.count_map_of_injective net.labels _ hinj (Sum.inr j)
      simp only [Sum.map_inr, id] at this
      rw [this, h.2]
    intro i
    rw [hl]
    exact key i

theorem trivalent_mapExt (net : Net K E) (e : E ≃ E') (h : net.Trivalent) :
    (net.mapExt e).Trivalent := by
  show ∀ v ∈ net.verts.map (Vtx.relabel (Sum.map e id)), v.arity ≤ 3
  intro v hv
  rw [List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  exact h u hu

theorem volume_mapExt [Fintype E] [Fintype E'] (net : Net K E) (e : E ≃ E') :
    (net.mapExt e).volume = net.volume := by
  simp [volume, mapExt, Fintype.card_congr e]

end Net

/-- Permuting the input bits does not change `vol_F2`. -/
theorem VolLE.perm {N : ℕ} {f : (Fin N → Bool) → Bool} {v : ℕ} (π : Equiv.Perm (Fin N))
    (h : VolLE f v) : VolLE (fun x => f (fun i => x (π i))) v := by
  obtain ⟨net, h1, h2, h3, h4⟩ := h
  refine ⟨net.mapExt π, Net.wf_mapExt net π h1, Net.trivalent_mapExt net π h2, fun x => ?_, ?_⟩
  · rw [Net.value_mapExt, h3]
  · rw [Net.volume_mapExt]; exact h4

/-! ## Non-vacuity: every function has a network of finite volume -/

/-- Every Boolean function on `n` bits has an exact trivalent F_2 network (via the hub's Shannon
construction, at most `5 * 2 ^ n - 4` gates, and T1). So `VolLE` is not vacuous. -/
theorem volLE_every (n : ℕ) (f : (Fin n → Bool) → Bool) : VolLE f (45 * 2 ^ n + 2 * n + 4) := by
  obtain ⟨gs, out, hok, hlen, _, hev⟩ :=
    PEqualNP.MetaComplexity.Helpers.shannon n f n le_rfl
  let C : Circuit := ⟨gs, out⟩
  have hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2 := fun g hg => (hok g hg).2
  have hf : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
    intro x
    show (wiresFrom gs (List.ofFn x)).getD out false = f x
    rw [hev (List.ofFn x) (by simp)]
    congr 1
    funext i
    rw [getD_ofFn_eq_rd]
    simp [rd]
  have := ((volLE_of_circuit C n hC).congr hf)
  refine this.mono ?_
  show 9 * gs.length + 2 * n + 4 ≤ 45 * 2 ^ n + 2 * n + 4
  omega

/-- The constant function `true` has volume at most `2 n` (n closers): the volume measure does not
make every function large. -/
theorem volLE_const_true (n : ℕ) : VolLE (fun _ : Fin n → Bool => true) (2 * n) := by
  refine ⟨init n, wf_init n, trivalent_init n, fun x => ?_, ?_⟩
  · rw [value_init]; simp
  · simp [Net.volume, init]; omega

/-! ## Sanity checks -/

/-- One internal wire closed at both ends by `(1, 1)`: the sum has two nonzero terms. -/
def twoTerms (K : Type) [CommSemiring K] : Net K (Fin 0) :=
  ⟨1, [closerV (Sum.inr 0), closerV (Sum.inr 0)]⟩
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp359/lean/SP359All.lean · wm__gh_jkivilin_065d9ebb_5

private theorem wm__gh_jkivilin_065d9ebb_5 : True := trivial

theorem twoTerms_wf (K : Type) [CommSemiring K] : (twoTerms K).WF := by
  constructor
  · intro e; exact e.elim0
  · intro i; rw [Fin.fin_one_eq_zero i]; rfl

/-- Over F_2 the two terms cancel: the sum is really taken in `ZMod 2`. -/
theorem twoTerms_zmod2 : (twoTerms (ZMod 2)).value Fin.elim0 = 0 := by
  rw [Net.value]
  show ∑ σ : Fin 1 → Bool, _ = _
  rw [sum_fin1]
  decide

/-- Over `ℕ` the same network has value `2`. -/
theorem twoTerms_nat : (twoTerms ℕ).value Fin.elim0 = 2 := by
  rw [Net.value]
  show ∑ σ : Fin 1 → Bool, _ = _
  rw [sum_fin1]
  rfl

/-- The one-gate AND circuit on two inputs (wires 0, 1; the gate is wire 2). -/
def andCircuit : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩], 2⟩

/-- T1's network for it represents AND, checked on all four inputs through the general theorem. -/
theorem andCircuit_net (x : Fin 2 → Bool) :
    (circNet andCircuit 2 : Net (ZMod 2) (Fin 2)).value x = if (x 0 && x 1) = true then 1 else 0 := by
  rw [value_circNet andCircuit 2 (by simp [andCircuit])]
  simp [andCircuit, Circuit.eval, Circuit.wires, GateOp.eval, List.ofFn_succ]

end SP359

/-
Side project 359, file 2 of 3: Distinct.lean.

THIS IS A FORMAL REDUCTION CONDITIONAL ON AN UNVERIFIED IMPORTED BOUND, NOT A LOWER BOUND.
The imported bound is display (49) of Zhou, arXiv 2611.38525v3, p. 143, attributed there to an
OpenAI manuscript ("The matrix multiplication exponent is nine fourths", Theorem 2.2); Zhou credits
the circuit consequence (Theorem 7.17) to Weis. Here (49) is the hypothesis `Hyp49` (D7). It is
never an axiom: every theorem that uses it takes it as an explicit argument. Nothing here says
whether (49) is true.

Contents:
* D5 list distinctness `D w` on `N_w = 2w * 2^w` bits (layout fixed below), D6 the padded
  language `PaddedLD`, D7 `Hyp49` and the weaker-looking `Hyp49Lin`, with `Hyp49 → Hyp49Lin`.
* T3 padding: a circuit for `PaddedLD` at length `N` gives a circuit of the same size, the same
  gate operations and the same fan-in for `D_w` at length `N_w`, `w = wOf N`.
* T4: `Hyp49 → ∀ c, PaddedLD ∉ SIZE (fun n => c * n)`, a form for all large lengths, and the
  quantitative form.
-/

namespace SP359

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.Helpers (wiresFrom wires_eq length_wiresFrom)

/-! ## D5: list distinctness -/

/-- `N_w = 2w * 2^w`: `2^w` words of `2w` bits. -/
def Nw (w : ℕ) : ℕ := 2 * w * 2 ^ w

theorem word_idx_lt {w : ℕ} (j : Fin (2 ^ w)) (b : Fin (2 * w)) : 2 * w * j + b < Nw w := by
  unfold Nw
  have hj : (j : ℕ) + 1 ≤ 2 ^ w := j.isLt
  have hb : (b : ℕ) < 2 * w := b.isLt
  calc 2 * w * j + b < 2 * w * j + 2 * w := by omega
    _ = 2 * w * (j + 1) := by ring
    _ ≤ 2 * w * 2 ^ w := Nat.mul_le_mul_left _ hj

/-- Word `j` of the list (layout fixed here): bits `2w*j, ..., 2w*j + 2w - 1`, in this order. -/
def word (w : ℕ) (x : Fin (Nw w) → Bool) (j : Fin (2 ^ w)) : Fin (2 * w) → Bool :=
  fun b => x ⟨2 * w * j + b, word_idx_lt j b⟩

/-- **D5.** `D w x = true` iff the `2^w` words of `x` are pairwise distinct ("no repeated word"). -/
def D (w : ℕ) (x : Fin (Nw w) → Bool) : Bool := decide (Function.Injective (word w x))

/-- Sanity: `D_1` on 4 bits is true exactly when the two 2-bit words differ. -/
theorem D_one (x : Fin (Nw 1) → Bool) :
    D 1 x = !((x ⟨0, by decide⟩ == x ⟨2, by decide⟩) && (x ⟨1, by decide⟩ == x ⟨3, by decide⟩)) := by
  revert x
  decide

/-! ### The bit layout does not matter

Zhou does not fix the order of the `N_w` bits. Any layout is an equivalence
`L : Fin (2^w) × Fin (2w) ≃ Fin N_w` (word, bit in word) ↦ position; `DL w L` is list
distinctness in that layout. Its volume equals that of `D w` (`word` is the layout
`stdLayout`), so `Hyp49` says the same for every layout (`hyp49At_layout`). -/

/-- List distinctness in the layout `L`. -/
def DL (w : ℕ) (L : Fin (2 ^ w) × Fin (2 * w) ≃ Fin (Nw w)) (x : Fin (Nw w) → Bool) : Bool :=
  decide (Function.Injective (fun j : Fin (2 ^ w) => fun b : Fin (2 * w) => x (L (j, b))))

/-- The layout of `word`: `(j, b) ↦ 2w * j + b`. -/
def stdLayout (w : ℕ) : Fin (2 ^ w) × Fin (2 * w) ≃ Fin (Nw w) :=
  finProdFinEquiv.trans (finCongr (by unfold Nw; ring))

theorem D_eq_DL_std (w : ℕ) : D w = DL w (stdLayout w) := by
  funext x
  unfold D DL word
  congr 2
  funext j b
  congr 1
  ext
  simp [stdLayout, finProdFinEquiv]
  ring

theorem volLE_DL_iff (w : ℕ) (L L' : Fin (2 ^ w) × Fin (2 * w) ≃ Fin (Nw w)) (v : ℕ) :
    VolLE (DL w L) v → VolLE (DL w L') v := by
  intro h
  have := h.perm (L.symm.trans L')
  refine this.congr (fun x => ?_)
  simp [DL]

/-- `VolLE` of list distinctness is the same in every layout. -/
theorem volLE_layout (w : ℕ) (L : Fin (2 ^ w) × Fin (2 * w) ≃ Fin (Nw w)) (v : ℕ) :
    VolLE (DL w L) v ↔ VolLE (D w) v := by
  rw [D_eq_DL_std]
  exact ⟨volLE_DL_iff w L _ v, volLE_DL_iff w _ L v⟩

/-! ## D6: the padded language -/

theorem Nw_lt_succ (w : ℕ) : Nw w < Nw (w + 1) := by
  unfold Nw
  rw [pow_succ]
  have : 0 < 2 ^ w := Nat.two_pow_pos w
  nlinarith

theorem Nw_strictMono : StrictMono Nw := strictMono_nat_of_lt_succ Nw_lt_succ

theorem le_Nw (w : ℕ) : w ≤ Nw w := by
  unfold Nw
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  nlinarith

theorem Nw_succ_le (w : ℕ) (hw : 1 ≤ w) : Nw (w + 1) ≤ 4 * Nw w := by
  unfold Nw
  rw [pow_succ]
  have : 0 < 2 ^ w := Nat.two_pow_pos w
  nlinarith

theorem four_le_Nw (w : ℕ) (hw : 1 ≤ w) : 4 ≤ Nw w := by
  have h1 : Nw 1 ≤ Nw w := Nw_strictMono.monotone hw
  have : Nw 1 = 4 := by decide
  omega

/-- The largest `w` with `N_w ≤ N` (`N_0 = 0`, so it exists; it is at most `N`). -/
def wOf (N : ℕ) : ℕ := Nat.findGreatest (fun w => Nw w ≤ N) N

theorem wOf_spec (N : ℕ) : Nw (wOf N) ≤ N :=
  Nat.findGreatest_spec (P := fun w => Nw w ≤ N) (Nat.zero_le N) (by simp [Nw])

theorem wOf_max (N : ℕ) : N < Nw (wOf N + 1) := by
  by_contra h'
  have h := not_lt.1 h'
  have h1 : wOf N + 1 ≤ N := (le_Nw _).trans h
  exact Nat.findGreatest_is_greatest (P := fun w => Nw w ≤ N) (Nat.lt_succ_self _) h1 h

theorem wOf_Nw (w : ℕ) : wOf (Nw w) = w := by
  have h1 := wOf_spec (Nw w)
  have h2 := wOf_max (Nw w)
  have a : wOf (Nw w) ≤ w := Nw_strictMono.le_iff_le.1 h1
  have b : w < wOf (Nw w) + 1 := Nw_strictMono.lt_iff_lt.1 h2
  omega

theorem wOf_mono {N N' : ℕ} (h : N ≤ N') : wOf N ≤ wOf N' := by
  have h1 := wOf_spec N
  have h2 := wOf_max N'
  have : wOf N < wOf N' + 1 := Nw_strictMono.lt_iff_lt.1 (by omega)
  omega

theorem le_four_Nw_wOf (N : ℕ) (hw : 1 ≤ wOf N) : N ≤ 4 * Nw (wOf N) := by
  have := wOf_max N
  have := Nw_succ_le (wOf N) hw
  omega

/-- **D6.** The padded language (Zhou, proof of Theorem 7.17): at length `N` take the largest `w`
with `N_w ≤ N`, apply `D_w` to the first `N_w` bits, ignore the rest. For `N < N_1 = 4` this
`w` is `0`, and `D_0` (one word of length `0`) is `true`: every string of length below 4 is in
the language. -/
def PaddedLD : Language Bool := {x | D (wOf x.length) (fun i => x.getD i false) = true}

theorem mem_PaddedLD (x : List Bool) :
    x ∈ PaddedLD ↔ D (wOf x.length) (fun i => x.getD i false) = true := Iff.rfl

theorem short_mem_PaddedLD (x : List Bool) (hx : x.length < 4) : x ∈ PaddedLD := by
  have h0 : wOf x.length = 0 := by
    have := wOf_max x.length
    by_contra hne
    have h1 : Nw 1 ≤ Nw (wOf x.length) := Nw_strictMono.monotone (by omega)
    have := wOf_spec x.length
    have : Nw 1 = 4 := by decide
    omega
  rw [mem_PaddedLD, h0]
  simp only [D, decide_eq_true_eq]
  intro a b _
  have ha := a.isLt
  have hb := b.isLt
  simp only [pow_zero] at ha hb
  exact Fin.ext (by omega)

/-! ## D7: the imported bound (49), as a hypothesis -/

/-- (49) with given `η` and `w0`: `η > 0` and, for every `w ≥ w0`, every exact trivalent F_2
network for `T_{D_w}` has volume `> N_w * w^η`, i.e. `vol_F2(T_{D_w}) > N_w w^η` (the minimum over
an empty set being `+∞`). -/
def Hyp49At (η : ℝ) (w0 : ℕ) : Prop :=
  0 < η ∧ ∀ w : ℕ, w0 ≤ w → ∀ v : ℕ, VolLE (D w) v → (Nw w : ℝ) * (w : ℝ) ^ η < v

/-- **D7.** Zhou's (49), in the bit layout of `word` (imported, unrefereed, unverified):
there are `η > 0` and `w0` such that `vol_F2(T_{D_w}) > N_w * w^η` for all `w ≥ w0`. -/
def Hyp49 : Prop := ∃ η : ℝ, ∃ w0 : ℕ, Hyp49At η w0

/-- The plan's form of (49): no network of volume `⌊N_w * w^η⌋` exists. Same statement. -/
theorem hyp49At_iff_floor (η : ℝ) (w0 : ℕ) :
    Hyp49At η w0 ↔
      0 < η ∧ ∀ w : ℕ, w0 ≤ w → ¬ VolLE (D w) ⌊(Nw w : ℝ) * (w : ℝ) ^ η⌋₊ := by
  have hX : ∀ w : ℕ, 0 ≤ (Nw w : ℝ) * (w : ℝ) ^ η := fun w =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  unfold Hyp49At
  constructor
  · rintro ⟨hη, h⟩
    refine ⟨hη, fun w hw hv => ?_⟩
    have h1 := h w hw _ hv
    have h2 := Nat.floor_le (hX w)
    linarith
  · rintro ⟨hη, h⟩
    refine ⟨hη, fun w hw v hv => ?_⟩
    by_contra hle
    have hle' : (v : ℝ) ≤ (Nw w : ℝ) * (w : ℝ) ^ η := not_lt.1 hle
    exact h w hw (hv.mono (Nat.le_floor hle'))

/-- (49) in an arbitrary layout `L w` is the same statement as `Hyp49At`. -/
theorem hyp49At_layout (η : ℝ) (w0 : ℕ)
    (L : ∀ w : ℕ, Fin (2 ^ w) × Fin (2 * w) ≃ Fin (Nw w)) :
    (0 < η ∧ ∀ w : ℕ, w0 ≤ w → ∀ v : ℕ, VolLE (DL w (L w)) v → (Nw w : ℝ) * (w : ℝ) ^ η < v) ↔
      Hyp49At η w0 := by
  unfold Hyp49At
  constructor
  · rintro ⟨hη, h⟩
    exact ⟨hη, fun w hw v hv => h w hw v ((volLE_layout w (L w) v).2 hv)⟩
  · rintro ⟨hη, h⟩
    exact ⟨hη, fun w hw v hv => h w hw v ((volLE_layout w (L w) v).1 hv)⟩

/-- The weaker-looking form: for every `c`, eventually `vol_F2(T_{D_w}) > c * N_w`. -/
def Hyp49Lin : Prop :=
  ∀ c : ℕ, ∃ w0 : ℕ, ∀ w : ℕ, w0 ≤ w → ∀ v : ℕ, VolLE (D w) v → c * Nw w < v

theorem hyp49Lin_of_hyp49 (h : Hyp49) : Hyp49Lin := by
  obtain ⟨η, w0, hη, hb⟩ := h
  intro c
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp359/lean/SP359All.lean · wm__gh_jkivilin_065d9ebb_6
  have ht : Filter.Tendsto (fun w : ℕ => (w : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  obtain ⟨w1, hw1⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop (c : ℝ))
  refine ⟨max w0 w1, fun w hw v hv => ?_⟩
  have hlt := hb w (le_of_max_le_left hw) v hv
  have hc : (c : ℝ) ≤ (w : ℝ) ^ η := hw1 w (le_of_max_le_right hw)
  have hN : (0 : ℝ) ≤ (Nw w : ℝ) := Nat.cast_nonneg _
  have : ((c * Nw w : ℕ) : ℝ) < v := by
    push_cast
    nlinarith
  exact_mod_cast this

/-- Non-vacuity of `Hyp49`'s form: every `D_w` has an exact trivalent F_2 network (so the
quantifier over networks is not over an empty set). -/
theorem volLE_D (w : ℕ) : VolLE (D w) (45 * 2 ^ Nw w + 2 * Nw w + 4) := volLE_every _ _

/-- No counting slip through an empty type: every network for `D_w` has volume at least `N_w`
(its exterior wires), and `D_1` is not constant. -/
theorem volLE_D_ge (w v : ℕ) (h : VolLE (D w) v) : Nw w ≤ v := h.card_le

private theorem wm__gh_jkivilin_065d9ebb_6 : True := trivial

theorem D_one_not_const : D 1 (fun _ => false) = false ∧ D 1 (fun i => decide ((i : ℕ) = 0)) = true := by
  decide

/-! ## T3: padding -/

/-- Wire renaming for running a circuit on `N` inputs with only its first `M ≤ N` inputs: an input
`i < M` stays, an input `M ≤ i < N` is sent to the index `M + s`, which never exists while the `s`
gates run and so reads `false`; a gate wire `N + g` becomes `M + g` (and so does every larger
index, keeping "does not exist yet" as it was). -/
def padMap (M N s : ℕ) (i : ℕ) : ℕ := if i < M then i else if i < N then M + s else i - (N - M)

/-- The renamed circuit. Same gates, operations and number of inputs per gate. -/
def padCircuit (C : Circuit) (M N : ℕ) : Circuit :=
  ⟨C.gates.map (fun g => ⟨g.op, g.inputs.map (padMap M N C.gates.length)⟩),
    padMap M N C.gates.length C.output⟩

theorem padCircuit_size (C : Circuit) (M N : ℕ) : (padCircuit C M N).size = C.size := by
  simp [padCircuit, Circuit.size]

theorem padCircuit_fanIn (C : Circuit) (M N : ℕ) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∀ g ∈ (padCircuit C M N).gates, g.inputs.length ≤ 2 := by
  intro g hg
  simp only [padCircuit, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  simpa using hC g0 hg0

theorem padCircuit_ops (C : Circuit) (M N : ℕ) (B : Set GateOp)
    (hC : ∀ g ∈ C.gates, g.op ∈ B ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ (padCircuit C M N).gates, g.op ∈ B ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [padCircuit, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  simpa using hC g0 hg0

theorem getD_snoc (l : List Bool) (v : Bool) (k : ℕ) :
    (l ++ [v]).getD k false =
      if k < l.length then l.getD k false else if k = l.length then v else false := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  · rw [List.getD_eq_default]
    simp
    omega

theorem pad_inv (M N s : ℕ) (hMN : M ≤ N) : ∀ (gs : List Gate) (w w' : List Bool) (j : ℕ),
    w.length = N + j → w'.length = M + j → j + gs.length ≤ s →
    (∀ i, w'.getD (padMap M N s i) false = w.getD i false) →
    ∀ i, (wiresFrom (gs.map (fun g => (⟨g.op, g.inputs.map (padMap M N s)⟩ : Gate))) w').getD
        (padMap M N s i) false = (wiresFrom gs w).getD i false
  | [], w, w', j, _, _, _, h => by simpa [wiresFrom] using h
  | g :: gs, w, w', j, hw, hw', hs, h => by
    set v := g.op.eval (g.inputs.map fun i => w.getD i false) with hv
    have hv' : g.op.eval ((g.inputs.map (padMap M N s)).map fun i => w'.getD i false) = v := by
      rw [hv, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact h i
    have step : ∀ (gs' : List Gate) (u : List Bool) (g' : Gate),
        wiresFrom (g' :: gs') u =
          wiresFrom gs' (u ++ [g'.op.eval (g'.inputs.map fun i => u.getD i false)]) :=
      fun _ _ _ => rfl
    intro i
    rw [List.map_cons, step, step]
    simp only at hv' ⊢
    rw [hv']
    simp only [List.length_cons] at hs
    apply pad_inv M N s hMN gs (w ++ [v]) (w' ++ [v]) (j + 1) (by simp [hw]; omega)
      (by simp [hw']; omega) (by omega)
    intro k
    rw [getD_snoc, getD_snoc, hw, hw']
    have hk := h k
    unfold padMap at hk ⊢
    by_cases a : k < M
    · rw [ifPos a] at hk ⊢
      rw [ifPos (by omega : k < M + j), ifPos (by omega : k < N + j)]
      exact hk
    · rw [ifNeg a] at hk ⊢
      by_cases b : k < N
      · rw [ifPos b] at hk ⊢
        rw [ifNeg (by omega : ¬ M + s < M + j), ifNeg (by omega : ¬ M + s = M + j),
          ifPos (by omega : k < N + j)]
        rw [← hk, List.getD_eq_default]
        omega
      · rw [ifNeg b] at hk ⊢
        by_cases c : k < N + j
        · rw [ifPos (by omega : k - (N - M) < M + j), ifPos c]
          exact hk
        · by_cases d : k = N + j
          · rw [ifNeg (by omega : ¬ k - (N - M) < M + j), ifPos (by omega : k - (N - M) = M + j),
              ifNeg c, ifPos d]
          · rw [ifNeg (by omega : ¬ k - (N - M) < M + j), ifNeg (by omega : ¬ k - (N - M) = M + j),
              ifNeg c, ifNeg d]

theorem padCircuit_eval (C : Circuit) (M N : ℕ) (hMN : M ≤ N) (x : List Bool)
    (hx : x.length = M) :
    (padCircuit C M N).eval x = C.eval (x ++ List.replicate (N - M) false) := by
  have base : ∀ i, x.getD (padMap M N C.gates.length i) false =
      (x ++ List.replicate (N - M) false).getD i false := by
    intro i
    unfold padMap
    by_cases a : i < M
    · rw [ifPos a, List.getD_append _ _ _ _ (by omega)]
    · rw [ifNeg a]
      by_cases b : i < N
      · rw [ifPos b, List.getD_eq_default _ _ (by omega),
          List.getD_append_right _ _ _ _ (by omega)]
        simp
      · rw [ifNeg b, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
  have := pad_inv M N C.gates.length hMN C.gates (x ++ List.replicate (N - M) false) x 0
    (by simp [hx]; omega) (by simp [hx]) (by omega) base C.output
  simpa [Circuit.eval, wires_eq, padCircuit] using this

/-- **T3 (padding).** A circuit deciding `PaddedLD` at length `N` gives, by the renaming above,
a circuit with the same number of gates (and the same operations and inputs per gate) that
computes `D_w` on `N_w` bits, `w = wOf N`. The ignored inputs are fixed to `false`; no gate is
added. -/
theorem padding (N : ℕ) (C : Circuit) (hC : C.Decides PaddedLD N) (w : ℕ) (hw : wOf N = w) :
    (padCircuit C (Nw w) N).size = C.size ∧
      ∀ y : Fin (Nw w) → Bool, (padCircuit C (Nw w) N).eval (List.ofFn y) = D w y := by
  subst hw
  refine ⟨padCircuit_size C _ _, fun y => ?_⟩
  have hMN := wOf_spec N
  rw [padCircuit_eval C _ N hMN (List.ofFn y) (by simp)]
  set z := List.ofFn y ++ List.replicate (N - Nw (wOf N)) false with hz
  have hzl : z.length = N := by simp [hz]; omega
  have hdec := hC z hzl
  rw [mem_PaddedLD, hzl] at hdec
  have hy : (fun i : Fin (Nw (wOf N)) => z.getD i false) = y := by
    funext i
    rw [hz, List.getD_append _ _ _ _ (by simp), getD_ofFn_eq_rd]
    simp [rd]
  rw [hy] at hdec
  exact Bool.eq_iff_iff.2 hdec

/-! ## T4: the conditional consequences of (49) -/

/-- **T4, quantitative form.** Assume (49) with `η`, `w0`. At every length `N` with
`wOf N ≥ w0` (every `N ≥ N_{w0}`), every circuit deciding `PaddedLD` whose gates read at most two
wires has `N_w * w^η < 9 * size + 2 * N_w + 4` and `N_w * w^η < 10 * size + 3 * N + 5`, where
`w = wOf N`; that is, more than `(N_w w^η - 3N - 5) / 10` gates. -/
theorem main_quant (η : ℝ) (w0 : ℕ) (h49 : Hyp49At η w0) (N : ℕ) (hN : w0 ≤ wOf N) (C : Circuit)
    (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (hdec : C.Decides PaddedLD N) :
    (Nw (wOf N) : ℝ) * (wOf N : ℝ) ^ η < 9 * C.size + 2 * Nw (wOf N) + 4 ∧
      (Nw (wOf N) : ℝ) * (wOf N : ℝ) ^ η < 10 * C.size + 3 * N + 5 := by
  obtain ⟨hsize, heval⟩ := padding N C hdec (wOf N) rfl
  have hvol := (volLE_of_circuit (padCircuit C (Nw (wOf N)) N) (Nw (wOf N))
    (padCircuit_fanIn C _ _ hC)).congr heval
  rw [hsize] at hvol
  have h1 := h49.2 (wOf N) hN _ hvol
  have hMN : Nw (wOf N) ≤ N := wOf_spec N
  refine ⟨by exact_mod_cast h1, ?_⟩
  have : ((9 * C.size + 2 * Nw (wOf N) + 4 : ℕ) : ℝ) ≤ ((10 * C.size + 3 * N + 5 : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  push_cast at h1 this
  linarith

theorem main_quant' (η : ℝ) (w0 : ℕ) (h49 : Hyp49At η w0) (N : ℕ) (hN : Nw w0 ≤ N)
    (C : Circuit) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (hdec : C.Decides PaddedLD N) :
    ((Nw (wOf N) : ℝ) * (wOf N : ℝ) ^ η - 3 * N - 5) / 10 < C.size := by
  have hw : w0 ≤ wOf N := by
    have := wOf_mono hN
    rwa [wOf_Nw] at this
  have := (main_quant η w0 h49 N hw C hC hdec).2
  linarith

/-- **T4, every large length.** If (49) holds, then for every `c`, at every large enough length
`N`, every circuit deciding `PaddedLD` whose gates read at most two wires has more than `c * N`
gates. -/
theorem main_all_lengths (h49 : Hyp49) (c : ℕ) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ C : Circuit,
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) → C.Decides PaddedLD N → c * N < C.size := by
  obtain ⟨w0, hw0⟩ := hyp49Lin_of_hyp49 h49 (36 * c + 3)
  refine ⟨Nw (max w0 1), fun N hN C hC hdec => ?_⟩
  have hw : max w0 1 ≤ wOf N := by
    have := wOf_mono hN
    rwa [wOf_Nw] at this
  set w := wOf N with hwdef
  have hw1 : 1 ≤ w := le_of_max_le_right hw
  obtain ⟨hsize, heval⟩ := padding N C hdec w hwdef.symm
  have hvol := (volLE_of_circuit (padCircuit C (Nw w) N) (Nw w)
    (padCircuit_fanIn C _ _ hC)).congr heval
  rw [hsize] at hvol
  by_contra hle'
  have hle := not_lt.1 hle'
  have hN4 : N ≤ 4 * Nw w := le_four_Nw_wOf N hw1
  have h4 : 4 ≤ Nw w := four_le_Nw w hw1
  have hs : C.size ≤ 4 * c * Nw w := by
    calc C.size ≤ c * N := hle
      _ ≤ c * (4 * Nw w) := Nat.mul_le_mul_left c hN4
      _ = 4 * c * Nw w := by ring
  have hv : 9 * C.size + 2 * Nw w + 4 ≤ (36 * c + 3) * Nw w := by nlinarith
  have := hw0 w (le_of_max_le_left hw) _ (hvol.mono hv)
  omega

/-- **T4 (main).** If (49) holds (in the layout of `word`), then for every `c` the padded
list-distinctness language is not in the hub's `SIZE (fun n => c * n)`. A formal reduction
conditional on an unverified imported bound, not a lower bound. -/
theorem main (h49 : Hyp49) (c : ℕ) : PaddedLD ∉ SIZE (fun n => c * n) := by
  intro hL
  obtain ⟨N0, hN0⟩ := main_all_lengths h49 c
  obtain ⟨C, hops, hsize, hdec⟩ := hL N0
  have := hN0 N0 le_rfl C (fun g hg => (hops g hg).2) hdec
  have hs : C.size ≤ c * N0 := hsize
  omega

/-- The same, from the weaker-looking hypothesis `Hyp49Lin` only. -/
theorem main_of_lin (h : Hyp49Lin) (c : ℕ) : PaddedLD ∉ SIZE (fun n => c * n) := by
  intro hL
  obtain ⟨w0, hw0⟩ := h (9 * c + 3)
  set w := max w0 1 with hwdef
  have hw1 : 1 ≤ w := le_max_right _ _
  obtain ⟨C, hops, hsize, hdec⟩ := hL (Nw w)
  obtain ⟨hsz, heval⟩ := padding (Nw w) C hdec w (wOf_Nw w)
  have hvol := (volLE_of_circuit (padCircuit C (Nw w) (Nw w)) (Nw w)
    (padCircuit_fanIn C _ _ (fun g hg => (hops g hg).2))).congr heval
  rw [hsz] at hvol
  have h4 : 4 ≤ Nw w := four_le_Nw w hw1
  have hv : 9 * C.size + 2 * Nw w + 4 ≤ (9 * c + 3) * Nw w := by
    have : C.size ≤ c * Nw w := hsize
    nlinarith
  have := hw0 w (le_max_left _ _) _ (hvol.mono hv)
  omega

end SP359

/-
Side project 359, file 3 of 3 (optional T5): Parity.lean.

THIS IS A FORMAL REDUCTION CONDITIONAL ON AN UNVERIFIED IMPORTED BOUND, NOT A LOWER BOUND.
Only the last theorem (`parity_bound_of_hyp49`) uses the imported bound (49), as the explicit
hypothesis `Hyp49`; the rest of this file uses no hypothesis.

T5 (357 NOTES T2 and REVIEW item 1): over F_2, the volume of exact trivalent networks and the size
of parity-nondeterministic fan-in-2 circuits ("f(x) = XOR over witness bits y of C(x, y)") are
equal up to constant factors, in both directions:
* `volLE_parity`: `s` gates and `r` witness bits give volume `<= 9 s + 2 n + 3 r + 4`;
* `parity_of_volLE`: volume `<= v` gives `r <= v` witness bits and at most `37 v + 1` AND/OR/NOT
  gates of fan-in at most two (36 per vertex for its table, by the hub's Shannon construction,
  plus one AND per vertex and one constant).
-/
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp359/lean/SP359All.lean · wm__gh_jkivilin_065d9ebb_7

namespace SP359

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.Helpers (wiresFrom wires_eq wiresFrom_append length_wiresFrom
  getD_wiresFrom Ok shannon)

/-- Parity over witness bits: `true` iff the number of `y : Fin r → Bool` with
`C(x, y) = true` is odd (`x` on wires `0..n-1`, `y` on wires `n..n+r-1`). -/
def parityOf (C : Circuit) (n r : ℕ) (x : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter
    (fun y : Fin r → Bool => C.eval (List.ofFn (Fin.append x y)) = true)).card)

private theorem wm__gh_jkivilin_065d9ebb_7 : True := trivial

theorem zmod2_natCast (k : ℕ) : (k : ZMod 2) = if Odd k then 1 else 0 := by
  split_ifs with h
  · exact (ZMod.natCast_eq_one_iff_odd).2 h
  · exact (ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 h)

theorem sum_indicator_zmod2 {α : Type} [Fintype α] (p : α → Bool) :
    (∑ a : α, (if p a = true then (1 : ZMod 2) else 0)) =
      if Odd (Finset.univ.filter (fun a => p a = true)).card then 1 else 0 := by
  rw [Finset.sum_boole, zmod2_natCast]

/-! ## T5a: parity circuit → network -/

/-- **T5a.** A circuit `C` on `n + r` inputs whose gates read at most two wires gives an exact
trivalent F_2 network for `x ↦ XOR_y C(x, y)` of volume at most `9 s + 2 n + 3 r + 4`: T1's network
for `C` with the `r` witness legs closed by `(1, 1)` tables. -/
theorem volLE_parity (C : Circuit) (n r : ℕ) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    VolLE (parityOf C n r) (9 * C.size + 2 * n + 3 * r + 4) := by
  refine ⟨closeAll r (circNet C (n + r)), wf_closeAll _ _ (wf_circNet C _),
    trivalent_closeAll _ _ (trivalent_circNet C _), fun x => ?_, ?_⟩
  · rw [value_closeAll]
    simp only [value_circNet C (n + r) hC]
    rw [sum_indicator_zmod2 (fun y : Fin r → Bool => C.eval (List.ofFn (Fin.append x y)))]
    simp [parityOf]
  · have hv := volume_circNet (K := ZMod 2) C (n + r)
    obtain ⟨a, b⟩ := size_closeAll (K := ZMod 2) r (circNet C (n + r))
    simp only [Net.volume, Fintype.card_fin] at hv ⊢
    rw [a, b]
    omega

/-! ## T5b: network → parity circuit -/

/-- Renaming the wires that gates read: gate wires `a + t` become `b + t`, and every other wire
index is sent below `b` or past all the new gates. -/
theorem rename_wires (ρ : ℕ → ℕ) (a b s : ℕ) (hρ : ∀ t, ρ (a + t) = b + t)
    (hlow : ∀ i, i < a → ρ i < b ∨ b + s ≤ ρ i) :
    ∀ (gs : List Gate) (cur cur' : List Bool) (j : ℕ), cur.length = a + j →
      cur'.length = b + j → j + gs.length ≤ s →
      (∀ i, cur'.getD (ρ i) false = cur.getD i false) →
      ∀ i, (wiresFrom (gs.map (fun g => (⟨g.op, g.inputs.map ρ⟩ : Gate))) cur').getD (ρ i) false =
        (wiresFrom gs cur).getD i false
  | [], cur, cur', j, _, _, _, h => by simpa [wiresFrom] using h
  | g :: gs, cur, cur', j, hc, hc', hs, h => by
    set v := g.op.eval (g.inputs.map fun i => cur.getD i false) with hv
    have hv' : g.op.eval ((g.inputs.map ρ).map fun i => cur'.getD i false) = v := by
      rw [hv, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact h i
    have step : ∀ (gs' : List Gate) (u : List Bool) (g' : Gate),
        wiresFrom (g' :: gs') u =
          wiresFrom gs' (u ++ [g'.op.eval (g'.inputs.map fun i => u.getD i false)]) :=
      fun _ _ _ => rfl
    intro i
    rw [List.map_cons, step, step]
    simp only at hv' ⊢
    rw [hv']
    simp only [List.length_cons] at hs
    apply rename_wires ρ a b s hρ hlow gs (cur ++ [v]) (cur' ++ [v]) (j + 1) (by simp [hc]; omega)
      (by simp [hc']; omega) (by omega)
    intro k
    rw [getD_snoc, getD_snoc, hc, hc']
    have hk := h k
    by_cases ha : k < a
    · rcases hlow k ha with hl | hl
      · rw [ifPos (by omega : ρ k < b + j), ifPos (by omega : k < a + j)]
        exact hk
      · rw [ifNeg (by omega : ¬ ρ k < b + j), ifNeg (by omega : ¬ ρ k = b + j),
          ifPos (by omega : k < a + j), ← hk, List.getD_eq_default]
        omega
    · obtain ⟨t, rfl⟩ : ∃ t, k = a + t := ⟨k - a, by omega⟩
      rw [hρ t] at hk ⊢
      by_cases c : t < j
      · rw [ifPos (by omega : b + t < b + j), ifPos (by omega : a + t < a + j)]
        exact hk
      · by_cases d : t = j
        · subst d
          rw [ifNeg (by omega : ¬ b + t < b + t), ifPos rfl, ifNeg (by omega : ¬ a + t < a + t),
            ifPos rfl]
        · rw [ifNeg (by omega : ¬ b + t < b + j), ifNeg (by omega : ¬ b + t = b + j),
            ifNeg (by omega : ¬ a + t < a + j), ifNeg (by omega : ¬ a + t = a + j)]

/-- The hub's Shannon circuit for `f` on `k` bits, reading the wires `ℓ 0, ..., ℓ (k-1)` of a wire
list of length `m` instead of its first `k` wires. -/
theorem reloc_shannon (k : ℕ) (f : (Fin k → Bool) → Bool) (ℓ : Fin k → ℕ) (m : ℕ)
    (hℓ : ∀ j, ℓ j < m) :
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun j => w.getD (ℓ j) false) := by
  obtain ⟨gs0, out0, hok, hlen, _, hev⟩ := shannon k f k le_rfl
  let ρ : ℕ → ℕ := fun i => if h : i < k then ℓ ⟨i, h⟩ else m + (i - k)
  refine ⟨gs0.map (fun g => ⟨g.op, g.inputs.map ρ⟩), ρ out0, ?_, by simpa using hlen, ?_⟩
  · intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    have := hok g0 hg0
    exact ⟨this.1, by simpa using this.2⟩
  · intro w hw
    let w0 : List Bool := List.ofFn (fun j : Fin k => w.getD (ℓ j) false)
    have hρ : ∀ t, ρ (k + t) = m + t := by
      intro t
      simp [ρ]
    have hlow : ∀ i, i < k → ρ i < m ∨ m + gs0.length ≤ ρ i := by
      intro i hi
      left
      simp only [ρ, difPos hi]
      exact hℓ _
    have base : ∀ i, w.getD (ρ i) false = w0.getD i false := by
      intro i
      by_cases hi : i < k
      · simp only [ρ, difPos hi, w0, getD_ofFn_eq_rd, rd]
      · rw [List.getD_eq_default _ _ (by simp only [ρ, difNeg hi]; omega),
          List.getD_eq_default _ _ (by simp only [w0, List.length_ofFn]; omega)]
    have := rename_wires ρ k m gs0.length hρ hlow gs0 w0 w 0 (by simp [w0]) (by simp [hw])
      (by simp) base out0
    rw [this, hev w0 (by simp [w0])]
    congr 1
    funext j
    rw [getD_ofFn_eq_rd]
    simp [rd]

/-- The indicator "table entry = 1" of a vertex. -/
def ind {L : Type} (v : Vtx (ZMod 2) L) (a : Fin v.arity → Bool) : Bool := decide (v.table a = 1)

/-- Gates computing `acc AND (AND over the vertices of ind)`, vertex by vertex: 36 gates for a
vertex's table (Shannon, arity at most 3) and one AND into the running wire. -/
theorem chain {n W : ℕ} (lw : Fin n ⊕ Fin W → ℕ) (P : ℕ) (hP : ∀ ℓ, lw ℓ < P) :
    ∀ (vs : List (Vtx (ZMod 2) (Fin n ⊕ Fin W))), (∀ v ∈ vs, v.arity ≤ 3) →
    ∀ (m acc : ℕ), P ≤ m → acc < m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length ≤ 37 * vs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false =
          (w.getD acc false && vs.all (fun v => ind v (fun j => w.getD (lw (v.label j)) false)))
  | [], _, m, acc, _, _ => ⟨[], acc, by simp, by simp, fun w _ => by simp [wiresFrom]⟩
  | v :: vs, hv, m, acc, hPm, hacc => by
    obtain ⟨gs1, o1, hok1, hlen1, hev1⟩ := reloc_shannon v.arity (ind v)
      (fun j => lw (v.label j)) m (fun j => by have := hP (v.label j); omega)
    have har : v.arity ≤ 3 := hv v (by simp)
    have h8 : 2 ^ v.arity ≤ 8 := by
      calc 2 ^ v.arity ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) har
        _ = 8 := by norm_num
    obtain ⟨gs3, o3, hok3, hlen3, hev3⟩ := chain lw P hP vs (fun u hu => hv u (by simp [hu]))
      (m + gs1.length + 1) (m + gs1.length) (by omega) (by omega)
    refine ⟨gs1 ++ [⟨GateOp.and, [acc, o1]⟩] ++ gs3, o3, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | rfl) | hg
      · exact hok1 g hg
      · exact ⟨by simp, by simp⟩
      · exact hok3 g hg
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      have hw1 : (wiresFrom gs1 w).length = m + gs1.length := by rw [length_wiresFrom, hw]
      set u := wiresFrom gs1 w with hu
      have hw2 : wiresFrom [⟨GateOp.and, [acc, o1]⟩] u =
          u ++ [u.getD acc false && u.getD o1 false] := by
        simp [wiresFrom, GateOp.eval]
      rw [hw2, hev3 _ (by simp [hw1])]
      have hlast : (u ++ [u.getD acc false && u.getD o1 false]).getD (m + gs1.length) false =
          (u.getD acc false && u.getD o1 false) := by
        rw [getD_snoc, hw1]
        simp
      have hrd : ∀ ℓ, (u ++ [u.getD acc false && u.getD o1 false]).getD (lw ℓ) false =
          w.getD (lw ℓ) false := by
        intro ℓ
        have := hP ℓ
        rw [List.getD_append _ _ _ _ (by omega), hu, getD_wiresFrom _ _ _ (by omega)]
      rw [hlast]
      simp only [hrd]
      rw [hu, hev1 w hw, getD_wiresFrom _ _ _ (by omega)]
      simp [Bool.and_assoc]

theorem prod_zmod2 (l : List (ZMod 2)) :
    l.prod = if l.all (fun a => decide (a = 1)) = true then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, ih, List.all_cons]
    have key : ∀ a : ZMod 2, ∀ b : Bool,
        a * (if b = true then 1 else 0) = if (decide (a = 1) && b) = true then 1 else 0 := by
      decide
    exact key a _

theorem ofFn_append_getD {n r : ℕ} (x : Fin n → Bool) (y : Fin r → Bool) (ℓ : Fin n ⊕ Fin r) :
    (List.ofFn (Fin.append x y)).getD
        (Sum.elim (fun i : Fin n => (i : ℕ)) (fun j : Fin r => n + (j : ℕ)) ℓ) false =
      Sum.elim x y ℓ := by
  rw [getD_ofFn_eq_rd]
  rcases ℓ with i | j
  · show rd (Fin.append x y) (i : ℕ) = x i
    unfold rd
    rw [difPos (by omega : (i : ℕ) < n + r)]
    exact Fin.append_left x y i
  · show rd (Fin.append x y) (n + (j : ℕ)) = y j
    unfold rd
    rw [difPos (by omega : n + (j : ℕ) < n + r)]
    exact Fin.append_right x y j

/-- **T5b.** An exact trivalent F_2 network of volume at most `v` for `f` gives a circuit with
`r ≤ v` witness bits and at most `37 v + 1` AND/OR/NOT gates of fan-in at most two with
`f x = XOR_y C(x, y)`. The witness bits are the internal wires; the circuit checks that every
vertex's table entry is `1`. -/
theorem parity_of_volLE {n : ℕ} (f : (Fin n → Bool) → Bool) (v : ℕ) (h : VolLE f v) :
    ∃ (C : Circuit) (r : ℕ),
      (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g.inputs.length ≤ 2) ∧
      r ≤ v ∧ C.size ≤ 37 * v + 1 ∧ ∀ x, f x = parityOf C n r x := by
  obtain ⟨net, _, htri, hrep, hvol⟩ := h
  let lw : Fin n ⊕ Fin net.W → ℕ := Sum.elim (fun i => (i : ℕ)) (fun j => n + j)
  have hP : ∀ ℓ, lw ℓ < n + net.W := by
    intro ℓ
    rcases ℓ with i | j
    · show (i : ℕ) < n + net.W
      omega
    · show n + (j : ℕ) < n + net.W
      omega
  obtain ⟨gs, out, hok, hlen, hev⟩ := chain lw (n + net.W) hP net.verts htri
    (n + net.W + 1) (n + net.W) (by omega) (by omega)
  refine ⟨⟨⟨GateOp.and, []⟩ :: gs, out⟩, net.W, ?_, ?_, ?_, fun x => ?_⟩
  · intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨by simp, by simp⟩
    · exact hok g hg
  · simp only [Net.volume, Fintype.card_fin] at hvol
    omega
  · simp only [Circuit.size, List.length_cons]
    simp only [Net.volume, Fintype.card_fin] at hvol
    omega
  · have hx := hrep x
    rw [Net.value] at hx
    have hterm : ∀ σ : Fin net.W → Bool,
        (net.verts.map (fun u => u.eval (Sum.elim x σ))).prod =
          if (Circuit.eval ⟨⟨GateOp.and, []⟩ :: gs, out⟩ (List.ofFn (Fin.append x σ))) = true
          then 1 else 0 := by
-- github.com/jkivilin/pequalnp-related-findings · pathfinding/sp359/lean/SP359All.lean · wm__gh_jkivilin_065d9ebb_8
      intro σ
      rw [prod_zmod2]
      have hw : (List.ofFn (Fin.append x σ)).length = n + net.W := by simp
      have hev' := hev (List.ofFn (Fin.append x σ) ++ [true])
        (by simp only [List.length_append, List.length_ofFn, List.length_singleton])
      have e1 : Circuit.eval ⟨⟨GateOp.and, []⟩ :: gs, out⟩ (List.ofFn (Fin.append x σ)) =
          (wiresFrom gs (List.ofFn (Fin.append x σ) ++ [true])).getD out false := by
        simp [Circuit.eval, wires_eq, wiresFrom, GateOp.eval]
      rw [e1, hev']
      have hacc : (List.ofFn (Fin.append x σ) ++ [true]).getD (n + net.W) false = true := by
        rw [getD_snoc, hw]
        simp
      have hrd : ∀ ℓ, (List.ofFn (Fin.append x σ) ++ [true]).getD (lw ℓ) false =
          Sum.elim x σ ℓ := by
        intro ℓ
        rw [List.getD_append _ _ _ _ (by rw [hw]; exact hP ℓ)]
        exact ofFn_append_getD x σ ℓ
      rw [hacc, Bool.true_and]
      simp only [hrd, List.all_map]
      congr 2
    simp only [hterm] at hx
    rw [sum_indicator_zmod2
      (fun σ : Fin net.W → Bool => Circuit.eval ⟨⟨GateOp.and, []⟩ :: gs, out⟩
        (List.ofFn (Fin.append x σ)))] at hx
    unfold parityOf
    have k : ∀ (b c : Prop) [Decidable b] [Decidable c],
        ((if b then (1 : ZMod 2) else 0) = if c then 1 else 0) → (b ↔ c) := by
      intro b c _ _ hbc
      by_cases hb : b <;> by_cases hc : c
      · exact iff_of_true hb hc
      · rw [ifPos hb, ifNeg hc] at hbc
        exact absurd hbc (by decide)
      · rw [ifNeg hb, ifPos hc] at hbc
        exact absurd hbc (by decide)
      · exact iff_of_false hb hc
    have hiff := k _ _ hx
    by_cases hf : f x = true
    · rw [hf]
      exact (decide_eq_true (hiff.2 hf)).symm
    · have hf' : f x = false := Bool.not_eq_true _ ▸ hf
      rw [hf']
      exact (decide_eq_false (fun ho => hf (hiff.1 ho))).symm

/-! ## Under (49): parity circuits for `D_w` -/

/-- If (49) holds (with `η`, `w0`), then for `w ≥ w0` every parity circuit for `D_w` with `r`
witness bits and gates reading at most two wires has `N_w * w^η < 9 s + 2 N_w + 3 r + 4`. -/
theorem parity_bound_of_hyp49 (η : ℝ) (w0 : ℕ) (h49 : Hyp49At η w0) (w : ℕ) (hw : w0 ≤ w)
    (C : Circuit) (r : ℕ) (hC : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hD : ∀ x, D w x = parityOf C (Nw w) r x) :
    (Nw w : ℝ) * (w : ℝ) ^ η < 9 * C.size + 2 * Nw w + 3 * r + 4 := by
  have hvol := (volLE_parity C (Nw w) r hC).congr (fun x => (hD x).symm)
  have := h49.2 w hw _ hvol
  exact_mod_cast this

end SP359

/-
Side project 359: axiom audit of the main theorems.
THIS IS A FORMAL REDUCTION CONDITIONAL ON AN UNVERIFIED IMPORTED BOUND, NOT A LOWER BOUND.
-/

#print axioms SP359.lemma_7_15
#print axioms SP359.volLE_of_circuit
#print axioms SP359.volLE_of_circuit'
#print axioms SP359.volLE_of_fanInTwo
#print axioms SP359.no_small_circuit
#print axioms SP359.volLE_every
#print axioms SP359.volLE_const_true
#print axioms SP359.twoTerms_zmod2
#print axioms SP359.twoTerms_nat
#print axioms SP359.andCircuit_net
#print axioms SP359.VolLE.perm
#print axioms SP359.D_one
#print axioms SP359.volLE_layout
#print axioms SP359.short_mem_PaddedLD
#print axioms SP359.hyp49At_layout
#print axioms SP359.hyp49At_iff_floor
#print axioms SP359.hyp49Lin_of_hyp49
#print axioms SP359.volLE_D
#print axioms SP359.volLE_D_ge
#print axioms SP359.D_one_not_const
#print axioms SP359.padCircuit_eval
#print axioms SP359.padding
#print axioms SP359.main_quant
#print axioms SP359.main_quant'
#print axioms SP359.main_all_lengths
#print axioms SP359.main
#print axioms SP359.main_of_lin
#print axioms SP359.volLE_parity
#print axioms SP359.parity_of_volLE
#print axioms SP359.parity_bound_of_hyp49
#check @SP359.main
#print SP359.Hyp49
#print SP359.Hyp49At
#print SP359.Hyp49Lin
#print SP359.PaddedLD
#print SP359.D
#print SP359.word
#print SP359.Nw
#print SP359.wOf
#print SP359.VolLE
#print SP359.Represents
#print SP359.Net
#print SP359.Net.WF
#print SP359.Net.Trivalent
#print SP359.Net.value
#print SP359.Net.volume
#print SP359.Vtx
#print SP359.parityOf

-- End of pathfinding/sp359/lean/SP359All.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_065d9ebb
