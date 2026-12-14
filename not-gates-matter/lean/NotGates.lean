import Mathlib

/-
  not-gates-matter/lean/NotGates.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_38a0d021.
-/

/-!
# NOT gates matter

`NotGates.not_gates_matter`: a monotone function that has small circuits with NOT gates and needs more than
every polynomial number of gates without them. `NotGates.few_not_gates` and `few_nots_summary`: the same
with all but a small fraction of the NOT gates that are ever needed.

The circuit definitions below are those of the pequalnp.com project (github.com/open-goat/pequalnp-proofs,
Apache 2.0). Further code from that project is marked where it appears: parts of L_clb_241 and L_clb_470.
-/

namespace PEqualNP.CircuitLowerBounds

/-- The operation of a gate. -/
inductive GateOp where
  /-- AND of all inputs (`true` on no inputs). -/
  | and
  /-- OR of all inputs (`false` on no inputs). -/
  | or
  /-- NOT of the first input. Further inputs are ignored; on no inputs it is `true`. -/
  | not
  /-- MOD `m`: `true` exactly when the number of true inputs is divisible by `m`. -/
  | mod (m : ℕ)
  /-- MAJORITY: `true` exactly when at least half of the inputs are true. -/
  | maj

/-- The value of a gate operation on the list of its input values. -/
def GateOp.eval : GateOp → List Bool → Bool
  | GateOp.and, l => l.all id
  | GateOp.or, l => l.any id
  | GateOp.not, l => !(l.headD false)
  | GateOp.mod m, l => decide (l.count true % m = 0)
  | GateOp.maj, l => decide (l.length ≤ 2 * l.count true)

/-- A gate: an operation and the wires it reads, in order, repetitions allowed. -/
structure Gate where
  /-- The operation. -/
  op : GateOp
  /-- The indices of the wires it reads. -/
  inputs : List ℕ

/-- A circuit: its gates in evaluation order and the index of its output wire. -/
structure Circuit where
  /-- The gates. Gate number `j` (from `0`) produces wire `(input length) + j`. -/
  gates : List Gate
  /-- The index of the output wire. -/
  output : ℕ

/-- The values of all wires of `C` on input `x`: the bits of `x`, then one value per gate. -/
def Circuit.wires (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- The value of `C` on input `x`: the value of its output wire (`false` if there is none). -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false

/-- The size of a circuit: its number of gates. Input wires are not counted. -/
def Circuit.size (C : Circuit) : ℕ :=
  C.gates.length

end PEqualNP.CircuitLowerBounds

namespace PEqualNP.MetaComplexity

/-- The circuit uses only AND, OR and NOT gates, each reading at most two wires. This is the
condition `PEqualNP.CircuitLowerBounds.SIZE` puts on its circuits. An AND gate reading no wire
is the constant `true` and an OR gate reading no wire is the constant `false`. -/
def FanInTwo (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
  ∀ g ∈ C.gates,
    g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    g.inputs.length ≤ 2

/-- The Boolean function `f` on `n` inputs has a circuit with at most `s` gates: some circuit
of AND, OR and NOT gates of fan-in at most two, with at most `s` gates, outputs `f x` on every
input `x`. Inputs are not counted. As in `PEqualNP.CircuitLowerBounds`, an output wire that
does not exist reads `false`, so the constant `false` has size zero. -/
def HasCircuitSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    FanInTwo C ∧ C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x

end PEqualNP.MetaComplexity

/-! The sunflower finder, pasted from the merged file Outside/L_clb_470.lean (Narrow, extensions, countCover,
Separated, packCore, findFlower; lines 896-913, 940-958, 1151-1152, 1208-1320), with `Fin q` replaced by
any type. -/

namespace NotGates

def Narrow {α : Type} [DecidableEq α] (F : Finset (Finset α)) (l : ℕ) : Prop :=
  ∀ X ∈ F, X.card ≤ l

def extensions {α : Type} [DecidableEq α] (F : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  F.filter fun X => A ⊆ X

theorem mem_exts {α : Type} [DecidableEq α] {F : Finset (Finset α)} {A X : Finset α} :
    X ∈ extensions F A ↔ X ∈ F ∧ A ⊆ X := by
  simp only [extensions, Finset.mem_filter]

theorem countCover {α β : Type*} [DecidableEq α]
    (A : Finset α) (I : Finset β) (f : β → Finset α) (w u : ℕ)
    (hc : ∀ x ∈ A, ∃ i ∈ I, x ∈ f i)
    (hb : ∀ i ∈ I, w * (f i).card ≤ u) :
    w * A.card ≤ I.card * u := by
  classical
  have hs : A ⊆ I.biUnion f := by
    intro x hx
    exact Finset.mem_biUnion.mpr (hc x hx)
  have hu : (I.biUnion f).card ≤ ∑ i ∈ I, (f i).card := by
    first | exact Finset.card_biUnion_le | exact?
  calc
    w * A.card ≤ w * (I.biUnion f).card :=
      Nat.mul_le_mul_left w (Finset.card_le_card hs)
    _ ≤ w * ∑ i ∈ I, (f i).card := Nat.mul_le_mul_left w hu
    _ = ∑ i ∈ I, w * (f i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _i ∈ I, u := Finset.sum_le_sum hb
    _ = _ := by simp


def Separated {α : Type} [DecidableEq α] (A : Finset α) (B : Finset (Finset α)) : Prop :=
  ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → ∀ i ∈ X, i ∈ Y → i ∈ A

theorem packCore {α : Type} [DecidableEq α] {l p r : ℕ} (hl : 0 < l) (hp : 0 < p)
    (F : Finset (Finset α)) (A : Finset α) (hw : Narrow F l)
    (hd : (l*p)^(r+1) < (extensions F A).card)
    (hs : ∀ i ∉ A, (extensions F (insert i A)).card ≤ (l*p)^r) :
    ∃ B ⊆ extensions F A, B.card = p ∧ Separated A B := by
  classical
  suffices go : ∀ n ≤ p, ∃ B ⊆ extensions F A, B.card = n ∧ Separated A B by
    exact go p le_rfl
  intro n
  induction n with
  | zero =>
    intro hn
    exact ⟨∅, Finset.empty_subset _, rfl, by simp [Separated]⟩
  | succ n ih =>
    intro hn
    obtain ⟨B,hB,hcard,hsep⟩ := ih (by omega)
    let H := B.biUnion fun X => X \ A
    have hH : H.card ≤ n*l := by
      have hh := countCover H B (fun X => X \ A) 1 l
        (fun i hi => Finset.mem_biUnion.mp hi) (by
          intro X hX
          simpa using (Finset.card_le_card (Finset.sdiff_subset :
            X \ A ⊆ X)).trans (hw X (mem_exts.mp (hB hX)).1))
      simpa [hcard] using hh
    let G := H.biUnion fun i => extensions F (insert i A)
    have hG : G.card ≤ H.card * (l*p)^r := by
      have hh := countCover G H (fun i => extensions F (insert i A)) 1
        ((l*p)^r) (fun X hX => Finset.mem_biUnion.mp hX) (by
          intro i hi
          obtain ⟨Y,hY,hiY⟩ := Finset.mem_biUnion.mp hi
          simpa using hs i (Finset.mem_sdiff.mp hiY).2)
      simpa using hh
    have hn' : n*l+1 ≤ l*p := by
      have hh := Nat.mul_le_mul_right l hn
      rw [Nat.succ_mul, Nat.mul_comm p l] at hh
      omega
    have hmpos : 0 < (l*p)^r := pow_pos (Nat.mul_pos hl hp) r
    have hsmall : (insert A G).card ≤ (l*p)^(r+1) := by
      calc
        (insert A G).card ≤ G.card+1 := Finset.card_insert_le _ _
        _ ≤ (n*l)*(l*p)^r+1 := by
          have hh := Nat.mul_le_mul_right ((l*p)^r) hH
          omega
        _ ≤ (n*l+1)*(l*p)^r := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ (l*p)*(l*p)^r := Nat.mul_le_mul_right _ hn'
        _ = _ := by rw [pow_succ, Nat.mul_comm]
    have hnew : ∃ X ∈ extensions F A, X ∉ insert A G := by
      by_contra! hnone
      have hh := Finset.card_le_card (show extensions F A ⊆ insert A G from hnone)
      omega
    obtain ⟨X,hX,hfresh⟩ := hnew
    have hxa : X ≠ A := fun he => hfresh (he ▸ Finset.mem_insert_self A G)
    have hnotG : X ∉ G := fun h => hfresh (Finset.mem_insert_of_mem h)
    have havoid {i : α} (hi : i ∈ X) (hH' : i ∈ H) : False := by
      apply hnotG
      apply Finset.mem_biUnion.mpr
      refine ⟨i,hH',mem_exts.mpr ⟨(mem_exts.mp hX).1, ?_⟩⟩
      exact Finset.insert_subset hi (mem_exts.mp hX).2
    have hxb : X ∉ B := by
      intro hmem
      apply hxa
      apply Finset.Subset.antisymm _ (mem_exts.mp hX).2
      intro i hi
      by_contra hia
      exact havoid hi (Finset.mem_biUnion.mpr ⟨X,hmem,Finset.mem_sdiff.mpr ⟨hi,hia⟩⟩)
    refine ⟨insert X B, Finset.insert_subset hX hB, by simp [hxb,hcard], ?_⟩
    intro Y hY Z hZ hyz i hiY hiZ
    rcases Finset.mem_insert.mp hY with heY | hy
    · subst Y
      rcases Finset.mem_insert.mp hZ with heZ | hz
      · exact False.elim (hyz heZ.symm)
      · by_contra hia
        exact havoid hiY (Finset.mem_biUnion.mpr ⟨Z,hz,Finset.mem_sdiff.mpr ⟨hiZ,hia⟩⟩)
    · rcases Finset.mem_insert.mp hZ with heZ | hz
      · subst Z
        by_contra hia
        exact havoid hiZ (Finset.mem_biUnion.mpr ⟨Y,hy,Finset.mem_sdiff.mpr ⟨hiY,hia⟩⟩)
      · exact hsep Y hy Z hz hyz i hiY hiZ

theorem findFlower {α : Type} [DecidableEq α] {l p : ℕ} (hl : 0 < l) (hp : 0 < p)
    (F : Finset (Finset α)) (hw : Narrow F l) (hd : (l*p)^l < F.card) :
    ∃ A : Finset α, ∃ B ⊆ extensions F A, B.card = p ∧ Separated A B := by
  classical
  have go : ∀ r (A : Finset α), A.card+r = l →
      (l*p)^r < (extensions F A).card →
      ∃ C : Finset α, ∃ B ⊆ extensions F C, B.card = p ∧ Separated C B := by
    intro r
    induction r with
    | zero =>
      intro A ha he
      have hsub : extensions F A ⊆ {A} := by
        intro X hX
        obtain ⟨hx,hax⟩ := mem_exts.mp hX
        have hle : X.card ≤ A.card := by simpa using (hw X hx).trans (by omega : l ≤ A.card)
        have heq : A = X := Finset.eq_of_subset_of_card_le hax hle
        simp [heq]
      have hh := Finset.card_le_card hsub
      simp at he hh
      omega
    | succ r ih =>
      intro A ha he
      by_cases hex : ∃ i ∉ A, (l*p)^r < (extensions F (insert i A)).card
      · obtain ⟨i,hi,hlarge⟩ := hex
        apply ih (insert i A) _ hlarge
        rw [Finset.card_insert_of_notMem hi]
        omega
      · have hs : ∀ i ∉ A, (extensions F (insert i A)).card ≤ (l*p)^r := by
          intro i hi
          exact le_of_not_gt (fun hh => hex ⟨i,hi,hh⟩)
        exact ⟨A, packCore hl hp F A hw he hs⟩
  apply go l ∅ (by simp)
  simpa [extensions] using hd


abbrev Col (V : ℕ) := Fin V → Bool
abbrev Edge (V : ℕ) := Fin V × Fin V

variable {V : ℕ}

/-- Every edge of the block has both ends of the same colour. -/
def Mono (c : Col V) (B : List (Edge V)) : Prop := ∀ e ∈ B, c e.1 = c e.2

def FreshBlock (B : List (Edge V)) (W : Fin V → Prop) : Prop :=
  (B.map Prod.fst).Nodup ∧ ∀ e ∈ B, ¬ W e.1 ∧ ∀ e' ∈ B, e.1 ≠ e'.2

def Seen (Bs : List (List (Edge V))) (v : Fin V) : Prop := ∃ B ∈ Bs, ∃ e ∈ B, v = e.1 ∨ v = e.2
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_1

private theorem wm__gh_jkivilin_38a0d021_1 : True := trivial

def Fresh : List (List (Edge V)) → Prop
  | [] => True
  | B :: Bs => Fresh Bs ∧ FreshBlock B (Seen Bs)

open Classical in
/-- The colourings in which no block is monochromatic. -/
noncomputable def bad (Bs : List (List (Edge V))) : Finset (Col V) :=
  Finset.univ.filter (fun c => ∀ B ∈ Bs, ¬ Mono c B)

/-- Give every first endpoint of the block the colour of its partner. -/
def fixB (B : List (Edge V)) (c : Col V) : Col V := fun v =>
  match B.find? (fun e => decide (e.1 = v)) with
  | some e => c e.2
  | none => c v

theorem fixB_off (B : List (Edge V)) (c : Col V) (v : Fin V) (h : ∀ e ∈ B, e.1 ≠ v) :
    fixB B c v = c v := by
  have : B.find? (fun e => decide (e.1 = v)) = none := by
    rw [List.find?_eq_none]
    intro e he
    simpa using h e he
  simp [fixB, this]

theorem fixB_on (B : List (Edge V)) (c : Col V) (hnd : (B.map Prod.fst).Nodup) (e : Edge V)
    (he : e ∈ B) : fixB B c e.1 = c e.2 := by
  unfold fixB
  cases h : B.find? (fun e' => decide (e'.1 = e.1)) with
  | none =>
    rw [List.find?_eq_none] at h
    have := h e he
    simp at this
  | some e' =>
    have h1 : e'.1 = e.1 := by simpa using List.find?_some h
    have h2 : e' ∈ B := List.mem_of_find?_eq_some h
    have : e' = e := List.inj_on_of_nodup_map hnd h2 he h1
    rw [this]

open Classical in
theorem step_count (Bs : List (List (Edge V))) (B : List (Edge V)) (hB : FreshBlock B (Seen Bs)) :
    (bad Bs).card ≤ 2 ^ B.length * ((bad Bs).filter (fun c => Mono c B)).card := by
  classical
  obtain ⟨hnd, hfr⟩ := hB
  have hoff : ∀ (c : Col V) (v : Fin V), Seen Bs v → fixB B c v = c v := by
    intro c v hv
    apply fixB_off
    intro e he hev
    exact (hfr e he).1 (hev ▸ hv)
  have hmono : ∀ c : Col V, Mono (fixB B c) B := by
    intro c e he
    rw [fixB_on B c hnd e he, fixB_off B c e.2 (fun e' he' h => (hfr e' he').2 e he h)]
  have hmaps : ∀ c ∈ bad Bs, (fixB B c, fun i : Fin B.length => c (B.get i).1) ∈
      ((bad Bs).filter (fun c => Mono c B)) ×ˢ (Finset.univ : Finset (Fin B.length → Bool)) := by
    intro c hc
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.2 ⟨?_, hmono c⟩, Finset.mem_univ _⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    intro B' hB' hm
    apply hc B' hB'
    intro e he
    have h1 := hm e he
    rw [hoff c e.1 ⟨B', hB', e, he, Or.inl rfl⟩, hoff c e.2 ⟨B', hB', e, he, Or.inr rfl⟩] at h1
    exact h1
  have hinj : Set.InjOn (fun c : Col V => (fixB B c, fun i : Fin B.length => c (B.get i).1))
      (bad Bs : Set (Col V)) := by
    intro c _ c' _ h
    have h1 : fixB B c = fixB B c' := congrArg Prod.fst h
    have h2 : (fun i : Fin B.length => c (B.get i).1) = fun i => c' (B.get i).1 := congrArg Prod.snd h
    funext v
    by_cases hv : ∃ e ∈ B, e.1 = v
    · obtain ⟨e, he, rfl⟩ := hv
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
      exact congrFun h2 i
    · push_neg at hv
      have := congrFun h1 v
      rw [fixB_off B c v hv, fixB_off B c' v hv] at this
      exact this
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product] at this
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin] at this
  rw [Nat.mul_comm] at this
  exact this

/-- Blocks of at most `s` edges, each fresh over the earlier ones: all of them fail to be monochromatic
in at most a fraction `(1 - 2^-s)^q` of the colourings. -/
theorem bad_count (s : ℕ) : ∀ Bs : List (List (Edge V)), Fresh Bs → (∀ B ∈ Bs, B.length ≤ s) →
    (bad Bs).card * 2 ^ (s * Bs.length) ≤ (2 ^ s - 1) ^ Bs.length * 2 ^ V := by
  classical
  intro Bs
  induction Bs with
  | nil =>
    intro _ _
    simp [bad]
  | cons B Bs ih =>
    intro hf hlen
    have ih' := ih hf.1 (fun B' hB' => hlen B' (List.mem_cons_of_mem _ hB'))
    have hstep := step_count Bs B hf.2
    have hb : B.length ≤ s := hlen B (by simp)
    have hsplit := Finset.card_filter_add_card_filter_not (s := bad Bs) (fun c => Mono c B)
    have hbad : bad (B :: Bs) = (bad Bs).filter (fun c => ¬ Mono c B) := by
      ext c
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, forall_eq_or_imp]
      tauto
    rw [hbad]
    obtain ⟨x, hx⟩ : ∃ x, x = (bad Bs).card := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = ((bad Bs).filter (fun c => Mono c B)).card := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = ((bad Bs).filter (fun c => ¬ Mono c B)).card := ⟨_, rfl⟩
    rw [← hx, ← hy] at hstep
    rw [← hx, ← hy, ← hz] at hsplit
    rw [← hx] at ih'
    rw [← hz]
    have h2 : 2 ^ B.length ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hb
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have hx2 : x ≤ 2 ^ s * y := hstep.trans (Nat.mul_le_mul_right _ h2)
    have hz2 : z * 2 ^ s ≤ (2 ^ s - 1) * x := by
      obtain ⟨t, ht⟩ : ∃ t, 2 ^ s = t + 1 := ⟨2 ^ s - 1, by omega⟩
      rw [ht] at hx2 ⊢
      simp only [Nat.add_sub_cancel]
      nlinarith
    calc z * 2 ^ (s * (B :: Bs).length)
        = (z * 2 ^ s) * 2 ^ (s * Bs.length) := by
          rw [List.length_cons, Nat.mul_succ, pow_add]; ring
      _ ≤ ((2 ^ s - 1) * x) * 2 ^ (s * Bs.length) := Nat.mul_le_mul_right _ hz2
      _ = (2 ^ s - 1) * (x * 2 ^ (s * Bs.length)) := by ring
      _ ≤ (2 ^ s - 1) * ((2 ^ s - 1) ^ Bs.length * 2 ^ V) := Nat.mul_le_mul_left _ ih'
      _ = (2 ^ s - 1) ^ (B :: Bs).length * 2 ^ V := by
          rw [List.length_cons, pow_succ]; ring

/-! ### Choosing fresh blocks among disjoint matchings -/

/-- A matching: edges written with the smaller end first, no two sharing an end. -/
def IsM (R : Finset (Edge V)) : Prop :=
  (∀ e ∈ R, e.1 < e.2) ∧
    ∀ e ∈ R, ∀ e' ∈ R, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2

def MonoF (c : Col V) (R : Finset (Edge V)) : Prop := ∀ e ∈ R, c e.1 = c e.2

open Classical in
noncomputable def orient (S : Fin V → Prop) (e : Edge V) : Edge V := if S e.1 then (e.2, e.1) else e

noncomputable def block (R : Finset (Edge V)) (S : Fin V → Prop) : List (Edge V) :=
  R.toList.map (orient S)

theorem orient_cases (S : Fin V → Prop) (e : Edge V) :
    (S e.1 ∧ orient S e = (e.2, e.1)) ∨ (¬ S e.1 ∧ orient S e = e) := by
  unfold orient
  by_cases h : S e.1
  · left; exact ⟨h, by rw [if_pos h]⟩
  · right; exact ⟨h, by rw [if_neg h]⟩

theorem block_fresh (R : Finset (Edge V)) (S : Fin V → Prop) (hR : IsM R)
    (hS : ∀ e ∈ R, ¬ (S e.1 ∧ S e.2)) :
    FreshBlock (block R S) S ∧ (∀ c, Mono c (block R S) ↔ MonoF c R) ∧ (block R S).length = R.card := by
  obtain ⟨hlt, hdis⟩ := hR
  have key : ∀ e ∈ R, ∀ e' ∈ R, (orient S e).1 = (orient S e').1 → e = e' := by
    intro e he e' he' h
    by_contra hne
    obtain ⟨h1, h2, h3, h4⟩ := hdis e he e' he' hne
    rcases orient_cases S e with ⟨-, h5⟩ | ⟨-, h5⟩ <;> rcases orient_cases S e' with ⟨-, h6⟩ | ⟨-, h6⟩ <;>
      rw [h5, h6] at h
    · exact h4 h
    · exact h3 h
    · exact h2 h
    · exact h1 h
  refine ⟨⟨?_, ?_⟩, ?_, by simp [block]⟩
  · unfold block
    rw [List.map_map]
    apply List.Nodup.map_on _ (Finset.nodup_toList R)
    intro e he e' he' h
    exact key e (Finset.mem_toList.1 he) e' (Finset.mem_toList.1 he') h
  · intro o ho
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    have he' := Finset.mem_toList.1 he
    constructor
    · rcases orient_cases S e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2]; exact fun h => hS e he' ⟨h1, h⟩
      · rw [h2]; exact h1
    · intro o' ho'
      obtain ⟨e', hel, rfl⟩ := List.mem_map.1 ho'
      have hel' := Finset.mem_toList.1 hel
      by_cases hee : e = e'
      · subst hee
        have := hlt e he'
        rcases orient_cases S e with ⟨-, h2⟩ | ⟨-, h2⟩
        · rw [h2]; exact fun h => by simp at h; omega
        · rw [h2]; exact fun h => by omega
      · obtain ⟨h1, h2, h3, h4⟩ := hdis e he' e' hel' hee
        rcases orient_cases S e with ⟨-, h5⟩ | ⟨-, h5⟩ <;>
          rcases orient_cases S e' with ⟨-, h6⟩ | ⟨-, h6⟩ <;> rw [h5, h6]
        · exact h3
        · exact h4
        · exact h1
        · exact h2
  · intro c
    unfold Mono MonoF block
    constructor
    · intro h e he
      have := h (orient S e) (List.mem_map.2 ⟨e, Finset.mem_toList.2 he, rfl⟩)
      rcases orient_cases S e with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h2] at this; exact this.symm
      · rw [h2] at this; exact this
    · intro h o ho
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
      have := h e (Finset.mem_toList.1 he)
      rcases orient_cases S e with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h2]; exact this.symm
      · rw [h2]; exact this

theorem seen_cons (B : List (Edge V)) (Bs : List (List (Edge V))) (v : Fin V) (h : Seen Bs v) :
    Seen (B :: Bs) v := by
  obtain ⟨B', hB', e, he, hv⟩ := h
  exact ⟨B', List.mem_cons_of_mem _ hB', e, he, hv⟩

theorem choose_blocks (s : ℕ) : ∀ Rs : List (Finset (Edge V)), (∀ R ∈ Rs, IsM R ∧ R.card ≤ s) →
    ∃ (Bs : List (List (Edge V))) (Rej : List (Finset (Edge V))), Fresh Bs ∧
      (∀ B ∈ Bs, B.length ≤ s ∧ ∃ R ∈ Rs, ∀ c, Mono c B ↔ MonoF c R) ∧
      Rs.length = Bs.length + Rej.length ∧ Rej.Sublist Rs ∧
      ∀ R ∈ Rej, ∃ e ∈ R, Seen Bs e.1 ∧ Seen Bs e.2 := by
  intro Rs
  induction Rs with
  | nil => intro _; exact ⟨[], [], trivial, by simp, rfl, List.Sublist.refl _, by simp⟩
  | cons R Rs ih =>
    intro h
    obtain ⟨Bs, Rej, hf, hB, hlen, hsub, hrej⟩ := ih (fun R' hR' => h R' (List.mem_cons_of_mem _ hR'))
    by_cases hin : ∃ e ∈ R, Seen Bs e.1 ∧ Seen Bs e.2
    · refine ⟨Bs, R :: Rej, hf, ?_, by simp [hlen]; omega, hsub.cons₂ R, ?_⟩
      · intro B hBm
        obtain ⟨h1, R', hR', h2⟩ := hB B hBm
        exact ⟨h1, R', List.mem_cons_of_mem _ hR', h2⟩
      · intro R' hR'
        rcases List.mem_cons.1 hR' with rfl | hR'
        · exact hin
        · exact hrej R' hR'
    · push_neg at hin
      obtain ⟨h1, h2, h3⟩ := block_fresh R (Seen Bs) (h R (by simp)).1
        (fun e he hh => hin e he hh.1 hh.2)
      refine ⟨block R (Seen Bs) :: Bs, Rej, ⟨hf, h1⟩, ?_, by simp [hlen]; omega, hsub.cons R, ?_⟩
      · intro B hBm
        rcases List.mem_cons.1 hBm with rfl | hBm
        · exact ⟨by rw [h3]; exact (h R (by simp)).2, R, by simp, h2⟩
        · obtain ⟨h4, R', hR', h5⟩ := hB B hBm
          exact ⟨h4, R', List.mem_cons_of_mem _ hR', h5⟩
      · intro R' hR'
        obtain ⟨e, he, h4, h5⟩ := hrej R' hR'
        exact ⟨e, he, seen_cons _ _ _ h4, seen_cons _ _ _ h5⟩

theorem rej_count : ∀ (Rej : List (Finset (Edge V))) (T : Finset (Edge V)),
    Rej.Pairwise (fun a b => Disjoint a b) → (∀ R ∈ Rej, ∃ e ∈ R, e ∈ T) → Rej.length ≤ T.card := by
  intro Rej
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_2
  induction Rej with
  | nil => intro T _ _; simp
  | cons R Rej ih =>
    intro T hp h
    obtain ⟨e, he, heT⟩ := h R (by simp)
    rw [List.pairwise_cons] at hp
    have := ih (T.erase e) hp.2 (by
      intro R' hR'
      obtain ⟨e', he', heT'⟩ := h R' (List.mem_cons_of_mem _ hR')
      refine ⟨e', he', Finset.mem_erase.2 ⟨?_, heT'⟩⟩
      rintro rfl
      exact Finset.disjoint_left.1 (hp.1 R' hR') he he')
    rw [Finset.card_erase_of_mem heT] at this
    have := Finset.card_pos.2 ⟨e, heT⟩
    simp only [List.length_cons]
    omega

open Classical in
noncomputable def seenSet (Bs : List (List (Edge V))) : Finset (Fin V) := Finset.univ.filter (Seen Bs)

private theorem wm__gh_jkivilin_38a0d021_2 : True := trivial

theorem seenSet_card (s : ℕ) : ∀ Bs : List (List (Edge V)), (∀ B ∈ Bs, B.length ≤ s) →
    (seenSet Bs).card ≤ 2 * s * Bs.length := by
  classical
  intro Bs
  induction Bs with
  | nil =>
    intro _
    have : seenSet ([] : List (List (Edge V))) = ∅ := by
      ext v; simp [seenSet, Seen]
    rw [this]; simp
  | cons B Bs ih =>
    intro h
    have ih' := ih (fun B' hB' => h B' (List.mem_cons_of_mem _ hB'))
    have hB := h B (by simp)
    have hsub : seenSet (B :: Bs) ⊆ seenSet Bs ∪ ((B.map Prod.fst).toFinset ∪ (B.map Prod.snd).toFinset) := by
      intro v hv
      simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨B', hB', e, he, hve⟩ := hv
      rcases List.mem_cons.1 hB' with rfl | hB'
      · apply Finset.mem_union_right
        rcases hve with rfl | rfl
        · exact Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩))
        · exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩))
      · apply Finset.mem_union_left
        simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨B', hB', e, he, hve⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (seenSet Bs) ((B.map Prod.fst).toFinset ∪ (B.map Prod.snd).toFinset)
    have h3 := Finset.card_union_le (B.map Prod.fst).toFinset (B.map Prod.snd).toFinset
    have h4 := List.toFinset_card_le (B.map Prod.fst)
    have h5 := List.toFinset_card_le (B.map Prod.snd)
    rw [List.length_map] at h4 h5
    simp only [List.length_cons]
    have : 2 * s * (Bs.length + 1) = 2 * s * Bs.length + 2 * s := by ring
    omega

/-- Among `r` pairwise disjoint matchings of at most `s` edges there are `q` fresh blocks with
`r ≤ q + (2 s q)^2`. -/
theorem forest_choice (s : ℕ) (Rs : List (Finset (Edge V))) (h : ∀ R ∈ Rs, IsM R ∧ R.card ≤ s)
    (hp : Rs.Pairwise (fun a b => Disjoint a b)) :
    ∃ Bs : List (List (Edge V)), Fresh Bs ∧
      (∀ B ∈ Bs, B.length ≤ s ∧ ∃ R ∈ Rs, ∀ c, Mono c B ↔ MonoF c R) ∧
      Rs.length ≤ Bs.length + (2 * s * Bs.length) ^ 2 := by
  classical
  obtain ⟨Bs, Rej, hf, hB, hlen, hsub, hrej⟩ := choose_blocks s Rs h
  refine ⟨Bs, hf, hB, ?_⟩
  have h1 := rej_count Rej (seenSet Bs ×ˢ seenSet Bs) (hp.sublist hsub) (by
    intro R hR
    obtain ⟨e, he, h2, h3⟩ := hrej R hR
    refine ⟨e, he, Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact h2
    · simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact h3)
  rw [Finset.card_product] at h1
  have h2 := seenSet_card s Bs (fun B hBm => (hB B hBm).1)
  have h3 : (seenSet Bs).card * (seenSet Bs).card ≤ (2 * s * Bs.length) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul h2 h2
  omega

/-! ### Perfect matchings (as involutions without fixed points) through a given matching -/

open Classical in
noncomputable def PMs (V : ℕ) : Finset (Equiv.Perm (Fin V)) :=
  Finset.univ.filter (fun π => (∀ v, π v ≠ v) ∧ ∀ v, π (π v) = v)

def Through (π : Equiv.Perm (Fin V)) (T : Finset (Edge V)) : Prop := ∀ e ∈ T, π e.1 = e.2

open Classical in
noncomputable def thr (T : Finset (Edge V)) : Finset (Equiv.Perm (Fin V)) :=
  (PMs V).filter (fun π => Through π T)

open Classical in
theorem pm_step (T : Finset (Edge V)) (u v : Fin V) (huv : u ≠ v)
    (hu : ∀ e ∈ T, u ≠ e.1 ∧ u ≠ e.2) (hv : ∀ e ∈ T, v ≠ e.1 ∧ v ≠ e.2) :
    (thr (insert (u, v) T)).card * (V - 2 * T.card - 1) ≤ (thr T).card := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin V), F = Finset.univ.filter
      (fun w => w ≠ u ∧ ∀ e ∈ T, w ≠ e.1 ∧ w ≠ e.2) := ⟨_, rfl⟩
  have hFc : V - 2 * T.card - 1 ≤ F.card := by
    have hsub : (Finset.univ : Finset (Fin V)) ⊆ F ∪ ({u} ∪ (T.image Prod.fst ∪ T.image Prod.snd)) := by
      intro w _
      by_cases hw : w ∈ F
      · exact Finset.mem_union_left _ hw
      · apply Finset.mem_union_right
        rw [hF] at hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hw
        by_cases hwu : w = u
        · exact Finset.mem_union_left _ (by simp [hwu])
        · have := hw hwu
          push_neg at this
          obtain ⟨e, he, h⟩ := this
          apply Finset.mem_union_right
          by_cases h1 : w = e.1
          · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, h1.symm⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, he, (h h1).symm⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le F ({u} ∪ (T.image Prod.fst ∪ T.image Prod.snd))
    have h3 := Finset.card_union_le ({u} : Finset (Fin V)) (T.image Prod.fst ∪ T.image Prod.snd)
    have h4 := Finset.card_union_le (T.image Prod.fst) (T.image Prod.snd)
    have h5 := Finset.card_image_le (s := T) (f := Prod.fst)
    have h6 := Finset.card_image_le (s := T) (f := Prod.snd)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h1 h3
    omega
  have hmaps : ∀ x ∈ thr (insert (u, v) T) ×ˢ F,
      (Equiv.swap v x.2 * x.1 * Equiv.swap v x.2) ∈ thr T := by
    rintro ⟨π, w⟩ hx
    obtain ⟨hπ, hw⟩ := Finset.mem_product.1 hx
    simp only [thr, PMs, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    obtain ⟨⟨hfp, hinv⟩, hthr⟩ := hπ
    rw [hF] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx'
      simp only [Equiv.Perm.mul_apply] at hx'
      have := congrArg (Equiv.swap v w) hx'
      rw [Equiv.swap_apply_self] at this
      exact hfp _ this
    · intro x
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self, hinv]
    · intro e he
      have h1 := hv e he
      have h2 := hw.2 e he
      simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h1.1) (Ne.symm h2.1), hthr e (Finset.mem_insert_of_mem he),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm h1.2) (Ne.symm h2.2)]
  have hinj : Set.InjOn (fun x : Equiv.Perm (Fin V) × Fin V => Equiv.swap v x.2 * x.1 * Equiv.swap v x.2)
      ((thr (insert (u, v) T) ×ˢ F : Finset (Equiv.Perm (Fin V) × Fin V)) :
        Set (Equiv.Perm (Fin V) × Fin V)) := by
    rintro ⟨π, w⟩ hx ⟨π', w'⟩ hx' h
    have key : ∀ (ρ : Equiv.Perm (Fin V)) (z : Fin V), (ρ, z) ∈ thr (insert (u, v) T) ×ˢ F →
        (Equiv.swap v z * ρ * Equiv.swap v z) u = z := by
      intro ρ z hz
      obtain ⟨hρ, hz'⟩ := Finset.mem_product.1 hz
      simp only [thr, Finset.mem_filter] at hρ
      rw [hF] at hz'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
      have h1 : ρ u = v := hρ.2 (u, v) (Finset.mem_insert_self _ _)
      simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne huv (Ne.symm hz'.1), h1, Equiv.swap_apply_left]
    simp only at h
    have hw : w = w' := by
      have h1 := key π w (Finset.mem_coe.1 hx)
      have h2 := key π' w' (Finset.mem_coe.1 hx')
      rw [h] at h1
      rw [← h1, h2]
    subst hw
    have : π = π' := by
      have h1 := congrArg (fun ρ => Equiv.swap v w * ρ * Equiv.swap v w) h
      simp only [mul_assoc, Equiv.swap_mul_self, mul_one] at h1
      simp only [← mul_assoc, Equiv.swap_mul_self, one_mul] at h1
      exact h1
    rw [this]
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product] at this
  exact (Nat.mul_le_mul_left _ hFc).trans this

/-- A matching of `t` edges lies in at most a fraction `w^-t` of the perfect matchings, when
`w + 2 t ≤ V + 1`. -/
theorem pm_count (w : ℕ) : ∀ T : Finset (Edge V), IsM T → w + 2 * T.card ≤ V + 1 →
    (thr T).card * w ^ T.card ≤ (PMs V).card := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _
    simp [thr, Through]
  | insert e T he ih =>
    intro hM hw
    rw [Finset.card_insert_of_notMem he] at hw ⊢
    have hM' : IsM T := ⟨fun e' he' => hM.1 e' (Finset.mem_insert_of_mem he'),
      fun e' he' e'' he'' hne => hM.2 e' (Finset.mem_insert_of_mem he') e'' (Finset.mem_insert_of_mem he'') hne⟩
    have ih' := ih hM' (by omega)
    have hlt := hM.1 e (Finset.mem_insert_self _ _)
    have hdis : ∀ e' ∈ T, e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2 := fun e' he' =>
      hM.2 e (Finset.mem_insert_self _ _) e' (Finset.mem_insert_of_mem he') (fun h => he (h ▸ he'))
    have hstep := pm_step T e.1 e.2 (ne_of_lt hlt) (fun e' he' => ⟨(hdis e' he').1, (hdis e' he').2.1⟩)
      (fun e' he' => ⟨(hdis e' he').2.2.1, (hdis e' he').2.2.2⟩)
    have hw' : w ≤ V - 2 * T.card - 1 := by omega
    calc (thr (insert e T)).card * w ^ (T.card + 1)
        = ((thr (insert e T)).card * w) * w ^ T.card := by rw [pow_succ]; ring
      _ ≤ ((thr (insert e T)).card * (V - 2 * T.card - 1)) * w ^ T.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw')
      _ ≤ (thr T).card * w ^ T.card := Nat.mul_le_mul_right _ hstep
      _ ≤ (PMs V).card := ih'


/-! ### Plucking -/

def PlusF (F : Finset (Finset (Edge V))) (π : Equiv.Perm (Fin V)) : Prop := ∃ T ∈ F, Through π T

def MinusF (F : Finset (Finset (Edge V))) (c : Col V) : Prop := ∃ T ∈ F, MonoF c T

theorem IsM.subset {X A : Finset (Edge V)} (h : IsM X) (hA : A ⊆ X) : IsM A :=
  ⟨fun e he => h.1 e (hA he), fun e he e' he' hne => h.2 e (hA he) e' (hA he') hne⟩

theorem fresh_drop : ∀ (k : ℕ) (Bs : List (List (Edge V))), Fresh Bs → Fresh (Bs.drop k) := by
  intro k
  induction k with
  | zero => intro Bs h; simpa using h
  | succ k ih =>
    intro Bs h
    cases Bs with
    | nil => simpa using h
    | cons B Bs => simpa using ih Bs h.1

open Classical in
theorem pluck1 (s p q : ℕ) (hs : 0 < s) (hp : 2 ≤ p) (hq : ∀ q', q' < q → q' + (2 * s * q') ^ 2 < p)
    (F : Finset (Finset (Edge V))) (hM : ∀ X ∈ F, IsM X ∧ X.card ≤ s) (hbig : (s * p) ^ s < F.card) :
    ∃ (F' : Finset (Finset (Edge V))) (N : Finset (Col V)), (∀ X ∈ F', IsM X ∧ X.card ≤ s) ∧
      F'.card < F.card ∧ (∀ π, PlusF F π → PlusF F' π) ∧ (∀ c, c ∉ N → MinusF F' c → MinusF F c) ∧
      N.card * 2 ^ (s * q) ≤ (2 ^ s - 1) ^ q * 2 ^ V := by
  obtain ⟨A, B, hB, hBc, hsep⟩ := findFlower hs (by omega) F (fun X hX => (hM X hX).2) hbig
  have hBF : ∀ X ∈ B, X ∈ F ∧ A ⊆ X := fun X hX => mem_exts.mp (hB hX)
  have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨X0, hX0⟩ := hBne
  have hAM : IsM A ∧ A.card ≤ s :=
    ⟨(hM X0 (hBF X0 hX0).1).1.subset (hBF X0 hX0).2,
      (Finset.card_le_card (hBF X0 hX0).2).trans (hM X0 (hBF X0 hX0).1).2⟩
  refine ⟨insert A (F \ B), Finset.univ.filter (fun c => MonoF c A ∧ ∀ X ∈ B, ¬ MonoF c X),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.1 hX with rfl | hX
    · exact hAM
    · exact hM X (Finset.mem_sdiff.1 hX).1
  · have h1 := Finset.card_insert_le A (F \ B)
    have h2 := Finset.card_sdiff_add_card_eq_card (show B ⊆ F from fun X hX => (hBF X hX).1)
    omega
  · rintro π ⟨T, hT, hthr⟩
    by_cases hTB : T ∈ B
    · exact ⟨A, Finset.mem_insert_self _ _, fun e he => hthr e ((hBF T hTB).2 he)⟩
    · exact ⟨T, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hT, hTB⟩), hthr⟩
  · rintro c hc ⟨T, hT, hmono⟩
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_3
    rcases Finset.mem_insert.1 hT with rfl | hT
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall] at hc
      obtain ⟨X, hX, hXm⟩ := hc hmono
      exact ⟨X, (hBF X hX).1, not_not.1 hXm⟩
    · exact ⟨T, (Finset.mem_sdiff.1 hT).1, hmono⟩
  · obtain ⟨Rs, hRs⟩ : ∃ Rs : List (Finset (Edge V)), Rs = B.toList.map (fun X => X \ A) := ⟨_, rfl⟩
    have hRmem : ∀ R ∈ Rs, ∃ X ∈ B, R = X \ A := by
      intro R hR
      rw [hRs] at hR
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hR
      exact ⟨X, Finset.mem_toList.1 hX, rfl⟩
    have h1 : ∀ R ∈ Rs, IsM R ∧ R.card ≤ s := by
      intro R hR
      obtain ⟨X, hX, rfl⟩ := hRmem R hR
      exact ⟨(hM X (hBF X hX).1).1.subset Finset.sdiff_subset,
        (Finset.card_le_card Finset.sdiff_subset).trans (hM X (hBF X hX).1).2⟩
    have h2 : Rs.Pairwise (fun a b => Disjoint a b) := by
      rw [hRs, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList B)
      intro X Y hX hY hne
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact (Finset.mem_sdiff.1 hi).2
        (hsep X (Finset.mem_toList.1 hX) Y (Finset.mem_toList.1 hY) hne i (Finset.mem_sdiff.1 hi).1
          (Finset.mem_sdiff.1 hi').1)
    obtain ⟨Bs, hf, hBs, hlen⟩ := forest_choice s Rs h1 h2
    have hRl : Rs.length = p := by rw [hRs, List.length_map, Finset.length_toList, hBc]
    have hqle : q ≤ Bs.length := by
      by_contra h
      have := hq Bs.length (by omega)
      omega
    have hbad := bad_count s (Bs.drop (Bs.length - q)) (fresh_drop _ _ hf)
      (fun B' hB' => (hBs B' (List.mem_of_mem_drop hB')).1)
    have hl : (Bs.drop (Bs.length - q)).length = q := by rw [List.length_drop]; omega
    rw [hl] at hbad
    refine (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans hbad
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    intro B' hB' hmono
    obtain ⟨-, R, hR, hiff⟩ := hBs B' (List.mem_of_mem_drop hB')
    obtain ⟨X, hX, rfl⟩ := hRmem R hR
    apply hc.2 X hX
    intro e he
    by_cases heA : e ∈ A
    · exact hc.1 e heA
    · exact (hiff c).1 hmono e (Finset.mem_sdiff.2 ⟨he, heA⟩)

open Classical in
/-- Plucking until at most `(s p)^s` matchings are left. -/
theorem compress (s p q : ℕ) (hs : 0 < s) (hp : 2 ≤ p) (hq : ∀ q', q' < q → q' + (2 * s * q') ^ 2 < p) :
    ∀ k, ∀ F : Finset (Finset (Edge V)), F.card = k → (∀ X ∈ F, IsM X ∧ X.card ≤ s) →
    ∃ (G : Finset (Finset (Edge V))) (N : Finset (Col V)), (∀ X ∈ G, IsM X ∧ X.card ≤ s) ∧
      G.card ≤ (s * p) ^ s ∧ (∀ π, PlusF F π → PlusF G π) ∧ (∀ c, c ∉ N → MinusF G c → MinusF F c) ∧
      N.card * 2 ^ (s * q) ≤ F.card * ((2 ^ s - 1) ^ q * 2 ^ V) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro F hk hM
    by_cases hbig : (s * p) ^ s < F.card
    · obtain ⟨F', N1, h1, h2, h3, h4, h5⟩ := pluck1 s p q hs hp hq F hM hbig
      obtain ⟨G, N2, g1, g2, g3, g4, g5⟩ := ih F'.card (by omega) F' rfl h1
      refine ⟨G, N1 ∪ N2, g1, g2, fun π h => g3 π (h3 π h), ?_, ?_⟩
      · intro c hc hG
        rw [Finset.mem_union, not_or] at hc
        exact h4 c hc.1 (g4 c hc.2 hG)
      · have hu := Finset.card_union_le N1 N2
        have hF : F'.card + 1 ≤ F.card := h2
        calc (N1 ∪ N2).card * 2 ^ (s * q) ≤ (N1.card + N2.card) * 2 ^ (s * q) :=
              Nat.mul_le_mul_right _ hu
          _ = N1.card * 2 ^ (s * q) + N2.card * 2 ^ (s * q) := by ring
          _ ≤ (2 ^ s - 1) ^ q * 2 ^ V + F'.card * ((2 ^ s - 1) ^ q * 2 ^ V) := Nat.add_le_add h5 g5
          _ = (F'.card + 1) * ((2 ^ s - 1) ^ q * 2 ^ V) := by ring
          _ ≤ F.card * ((2 ^ s - 1) ^ q * 2 ^ V) := Nat.mul_le_mul_right _ hF
    · exact ⟨F, ∅, hM, by omega, fun π h => h, fun c _ h => h, by simp⟩


/-! ### One gate -/

open PEqualNP.CircuitLowerBounds

private theorem wm__gh_jkivilin_38a0d021_3 : True := trivial

theorem through_isM {π : Equiv.Perm (Fin V)} (hπ : π ∈ PMs V) {T : Finset (Edge V)}
    (hlt : ∀ e ∈ T, e.1 < e.2) (hthr : Through π T) : IsM T := by
  classical
  simp only [PMs, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
  obtain ⟨-, hinv⟩ := hπ
  refine ⟨hlt, ?_⟩
  intro e he e' he' hne
  have h1 := hthr e he
  have h2 := hthr e' he'
  have l1 := hlt e he
  have l2 := hlt e' he'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply hne
    apply Prod.ext h
    rw [← h1, ← h2, h]
  · intro h
    have h3 : e.2 = e'.1 := by rw [← h1, h, ← h2, hinv]
    rw [h, h3] at l1
    exact lt_asymm l1 l2
  · intro h
    have h3 : e.1 = e'.2 := by rw [← h2, ← h, ← h1, hinv]
    rw [h, h3] at l1
    exact lt_asymm l1 l2
  · intro h
    apply hne
    have h3 : e.1 = e'.1 := π.injective (by rw [h1, h2, h])
    exact Prod.ext h3 h

theorem unionBound {α : Type*} [DecidableEq α] (a : ℕ) (X Y : Finset α) :
    a * (X ∪ Y).card ≤ a * X.card + a * Y.card := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left a (Finset.card_union_le X Y)

structure Params where
  V : ℕ
  s : ℕ
  p : ℕ
  q : ℕ
  w : ℕ

namespace Params

def M (d : Params) := (d.s * d.p) ^ d.s

/-- The weight of one lost colouring: `K d / 2^(s q)` is the bound on the fraction lost in one pluck. -/
def K (d : Params) := (2 ^ d.s - 1) ^ d.q * 2 ^ d.V

structure Regular (d : Params) : Prop where
  hs : 0 < d.s
  hp : 2 ≤ d.p
  hq : ∀ q', q' < d.q → q' + (2 * d.s * q') ^ 2 < d.p
  hw : d.w + 2 * (d.s + 1) ≤ d.V + 1

theorem Mtwo (d : Params) (h : Regular d) : 2 ≤ d.M := by
  have hs := h.hs
  have hp := h.hp
  have hb : 2 ≤ d.s * d.p := by nlinarith
  have hh : (d.s * d.p) ^ 1 ≤ (d.s * d.p) ^ d.s := Nat.pow_le_pow_right (by omega) (by omega)
  change 2 ≤ (d.s * d.p) ^ d.s
  exact hb.trans (by simpa only [pow_one] using hh)

structure Loss (d : Params) where
  pos : Finset (Equiv.Perm (Fin d.V))
  neg : Finset (Col d.V)

def zeroLoss (d : Params) : Loss d := ⟨∅, ∅⟩

noncomputable def merge {d : Params} (e u : Loss d) : Loss d := by
  classical
  exact ⟨e.pos ∪ u.pos, e.neg ∪ u.neg⟩

def Cost {d : Params} (e : Loss d) (t : ℕ) : Prop :=
  d.w ^ (d.s + 1) * e.pos.card ≤ t * (PMs d.V).card ∧ 2 ^ (d.s * d.q) * e.neg.card ≤ t * d.K

theorem addCost {d : Params} {e u : Loss d} {s t : ℕ} (he : Cost e s) (hu : Cost u t) :
    Cost (merge e u) (s + t) := by
  classical
  constructor
  · exact (unionBound _ e.pos u.pos).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add he.1 hu.1)
  · exact (unionBound _ e.neg u.neg).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add he.2 hu.2)

structure Signal (d : Params) where
  fam : Finset (Finset (Edge d.V))
  pos : Equiv.Perm (Fin d.V) → Bool
  neg : Col d.V → Bool

def Good {d : Params} (e : Loss d) (a : Signal d) : Prop :=
  (∀ X ∈ a.fam, IsM X ∧ X.card ≤ d.s) ∧ a.fam.card ≤ d.M ∧
  (∀ π ∈ PMs d.V, π ∉ e.pos → a.pos π = true → PlusF a.fam π) ∧
  (∀ c, c ∉ e.neg → MinusF a.fam c → a.neg c = true)

theorem weaken {d : Params} {e : Loss d} (u : Loss d) {a : Signal d} (h : Good e a) :
    Good (merge e u) a := by
  classical
  exact ⟨h.1, h.2.1,
    fun K hK hn => h.2.2.1 K hK (fun he => hn (Finset.mem_union_left _ he)),
    fun χ hn => h.2.2.2 χ (fun he => hn (Finset.mem_union_left _ he))⟩

def bop (a x y : Bool) : Bool :=
  if a then x && y else x || y

def joinP (a : Bool) (P Q : Prop) : Prop :=
  if a then P ∧ Q else P ∨ Q


theorem bop_true (a x y : Bool) :
    bop a x y = true ↔ joinP a (x = true) (y = true) := by
  cases a <;> cases x <;> cases y <;> simp [bop, joinP]

theorem join_mono (a : Bool) {P Q R S : Prop}
    (hp : P → R) (hq : Q → S) : joinP a P Q → joinP a R S := by
  cases a <;> simp only [joinP, Bool.false_eq_true, if_false, if_true]
  · exact Or.imp hp hq
  · exact And.imp hp hq


open Classical in
theorem rawGate (d : Params) (h : Regular d) (a : Bool) (F G : Finset (Finset (Edge d.V)))
    (hf : ∀ X ∈ F, IsM X ∧ X.card ≤ d.s) (hg : ∀ X ∈ G, IsM X ∧ X.card ≤ d.s)
    (hfM : F.card ≤ d.M) (hgM : G.card ≤ d.M) :
    ∃ (R : Finset (Finset (Edge d.V))) (E : Finset (Equiv.Perm (Fin d.V))),
      (∀ X ∈ R, IsM X ∧ X.card ≤ d.s) ∧ R.card ≤ d.M ^ 2 ∧
      d.w ^ (d.s + 1) * E.card ≤ d.M ^ 2 * (PMs d.V).card ∧
      (∀ π ∈ PMs d.V, π ∉ E → joinP a (PlusF F π) (PlusF G π) → PlusF R π) ∧
      (∀ c : Col d.V, MinusF R c → joinP a (MinusF F c) (MinusF G c)) := by
  cases a with
  | false =>
    refine ⟨F ∪ G, ∅, ?_, ?_, by simp, ?_, ?_⟩
    · intro X hX
      exact (Finset.mem_union.mp hX).elim (hf X) (hg X)
    · have htwo := Mtwo d h
      have hsum := Finset.card_union_le F G
      have hh := Nat.mul_le_mul_right d.M htwo
      nlinarith
    · intro π _ _ hpass
      rcases (show PlusF F π ∨ PlusF G π from hpass) with ⟨X, hX, hs⟩ | ⟨X, hX, hs⟩
      · exact ⟨X, Finset.mem_union_left _ hX, hs⟩
      · exact ⟨X, Finset.mem_union_right _ hX, hs⟩
    · intro c hpass
      obtain ⟨X, hX, hc⟩ := hpass
      rcases Finset.mem_union.mp hX with hF | hG
      · exact Or.inl ⟨X, hF, hc⟩
      · exact Or.inr ⟨X, hG, hc⟩
  | true =>
    obtain ⟨T, hTdef⟩ : ∃ T : Finset (Finset (Edge d.V)), T = (F ×ˢ G).image (fun z => z.1 ∪ z.2) :=
      ⟨_, rfl⟩
    have hT : T.card ≤ d.M ^ 2 := by
      rw [hTdef]
      calc ((F ×ˢ G).image fun z => z.1 ∪ z.2).card ≤ (F ×ˢ G).card := Finset.card_image_le
        _ ≤ d.M ^ 2 := by
          rw [Finset.card_product, pow_two]
          exact Nat.mul_le_mul hfM hgM
    have hH : (T.filter fun X => IsM X ∧ d.s < X.card).card ≤ d.M ^ 2 :=
      (Finset.card_filter_le _ _).trans hT
    refine ⟨T.filter (fun X => IsM X ∧ X.card ≤ d.s),
      (T.filter fun X => IsM X ∧ d.s < X.card).biUnion (fun X => thr X),
      fun X hX => (Finset.mem_filter.mp hX).2, (Finset.card_filter_le _ _).trans hT, ?_, ?_, ?_⟩
    · have hh := countCover ((T.filter fun X => IsM X ∧ d.s < X.card).biUnion (fun X => thr X))
        (T.filter fun X => IsM X ∧ d.s < X.card) (fun X => thr X) (d.w ^ (d.s + 1)) (PMs d.V).card
        (fun π hπ => Finset.mem_biUnion.mp hπ) (by
          intro X hX
          obtain ⟨hXM, hXc⟩ := (Finset.mem_filter.mp hX).2
          obtain ⟨T0, hT0, hT0c⟩ := Finset.exists_subset_card_eq (show d.s + 1 ≤ X.card from hXc)
          have h1 := pm_count d.w T0 (hXM.subset hT0) (by rw [hT0c]; exact h.hw)
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_4
          rw [hT0c] at h1
          have h2 : (thr X).card ≤ (thr T0).card := by
            apply Finset.card_le_card
            intro π hπ
            simp only [thr, Finset.mem_filter] at hπ ⊢
            exact ⟨hπ.1, fun e he => hπ.2 e (hT0 he)⟩
          calc d.w ^ (d.s + 1) * (thr X).card ≤ d.w ^ (d.s + 1) * (thr T0).card :=
                Nat.mul_le_mul_left _ h2
            _ = (thr T0).card * d.w ^ (d.s + 1) := Nat.mul_comm _ _
            _ ≤ (PMs d.V).card := h1)
      exact hh.trans (Nat.mul_le_mul_right _ hH)
    · intro π hπ hE hpass
      obtain ⟨⟨X, hX, hx⟩, ⟨Y, hY, hy⟩⟩ := (show PlusF F π ∧ PlusF G π from hpass)
      have ht : X ∪ Y ∈ T := by
        rw [hTdef]
        exact Finset.mem_image.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hX, hY⟩, rfl⟩
      have hthr : Through π (X ∪ Y) := fun e he =>
        (Finset.mem_union.1 he).elim (hx e) (hy e)
      have hM : IsM (X ∪ Y) := through_isM hπ (fun e he =>
        (Finset.mem_union.1 he).elim ((hf X hX).1.1 e) ((hg Y hY).1.1 e)) hthr
      have hsize : (X ∪ Y).card ≤ d.s := by
        by_contra! hgt
        exact hE (Finset.mem_biUnion.mpr ⟨X ∪ Y, Finset.mem_filter.mpr ⟨ht, hM, hgt⟩,
          Finset.mem_filter.mpr ⟨hπ, hthr⟩⟩)
      exact ⟨X ∪ Y, Finset.mem_filter.mpr ⟨ht, hM, hsize⟩, hthr⟩
    · intro c hpass
      obtain ⟨U, hU, hc⟩ := hpass
      have hU' := (Finset.mem_filter.mp hU).1
      rw [hTdef] at hU'
      obtain ⟨⟨X, Y⟩, hxy, he⟩ := Finset.mem_image.mp hU'
      change X ∪ Y = U at he
      subst U
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      exact And.intro ⟨X, hx, fun e he => hc e (Finset.mem_union_left _ he)⟩
        ⟨Y, hy, fun e he => hc e (Finset.mem_union_right _ he)⟩

private theorem wm__gh_jkivilin_38a0d021_4 : True := trivial

def combined {d : Params} (a : Bool) (F : Finset (Finset (Edge d.V))) (x y : Signal d) : Signal d :=
  ⟨F, fun K => bop a (x.pos K) (y.pos K), fun χ => bop a (x.neg χ) (y.neg χ)⟩

theorem combine {d : Params} (h : Regular d) (a : Bool) (e : Loss d) (x y : Signal d)
    (hx : Good e x) (hy : Good e y) :
    ∃ F u, Cost u (d.M ^ 2) ∧ Good (merge e u) (combined a F x y) := by
  classical
  obtain ⟨R, E, hr, hrM, hE, hrp, hrn⟩ := rawGate d h a x.fam y.fam hx.1 hy.1 hx.2.1 hy.2.1
  obtain ⟨F, N, hf, hM, hp, hn, hN⟩ := compress d.s d.p d.q h.hs h.hp h.hq R.card R rfl hr
  refine ⟨F, ⟨E, N⟩, ⟨hE, ?_⟩, hf, hM, ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact hN.trans (Nat.mul_le_mul_right _ hrM)
  · intro K hK hnot hv
    have hne : K ∉ e.pos := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnu : K ∉ E := fun hh => hnot (Finset.mem_union_right _ hh)
    apply hp
    apply hrp K hK hnu
    exact join_mono a (hx.2.2.1 K hK hne) (hy.2.2.1 K hK hne) ((bop_true _ _ _).mp hv)
  · intro χ hnot hpass
    have hne : χ ∉ e.neg := fun hh => hnot (Finset.mem_union_left _ hh)
    have hnu : χ ∉ N := fun hh => hnot (Finset.mem_union_right _ hh)
    apply (bop_true _ _ _).mpr
    exact join_mono a (hx.2.2.2 χ hne) (hy.2.2.2 χ hne) (hrn χ (hn χ hnu hpass))

def constSig (d : Params) (a : Bool) : Signal d :=
  ⟨if a then {∅} else ∅, fun _ => a, fun _ => a⟩

theorem constGood {d : Params} (h : Regular d) (e : Loss d) (a : Bool) : Good e (constSig d a) := by
  have htwo := Mtwo d h
  cases a
  · refine ⟨by simp [constSig], by simp [constSig], ?_, ?_⟩
    · intro π _ _ hv; simp [constSig] at hv
    · rintro c _ ⟨T, hT, -⟩; simp [constSig] at hT
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro X hX
      have : X = ∅ := by simpa [constSig] using hX
      rw [this]
      exact ⟨⟨by simp, by simp⟩, by simp⟩
    · simp [constSig]; omega
    · intro π _ _ _
      exact ⟨∅, by simp [constSig], fun e he => by simp at he⟩
    · intro c _ _; rfl

theorem readGood {α : Type*} {P : α → Prop} (xs : List α) (z : α)
    (hz : P z) (hx : ∀ x ∈ xs, P x) (i : ℕ) : P (xs.getD i z) := by
  induction xs generalizing i with
  | nil => simpa [List.getD] using hz
  | cons x xs ih =>
    cases i with
    | zero => simpa [List.getD] using hx x (by simp)
    | succ i =>
      simpa [List.getD] using ih (fun y hy => hx y (by simp [hy])) i

theorem mapRead {α β : Type*} (f : α → β) (xs : List α) (i : ℕ) (z : α) :
    f (xs.getD i z) = (xs.map f).getD i (f z) := by
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

def opOf : Bool → GateOp
  | true => GateOp.and
  | false => GateOp.or

theorem padEval (a : Bool) (xs : List Bool) (hlen : xs.length ≤ 2) :
    bop a (xs.getD 0 a) (xs.getD 1 a) = (opOf a).eval xs := by
  cases xs with
  | nil => cases a <;> rfl
  | cons x xs =>
    cases xs with
    | nil => cases a <;> cases x <;> rfl
    | cons y xs =>
      cases xs with
      | nil => cases a <;> cases x <;> cases y <;> rfl
      | cons z zs => simp at hlen

def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem simulation {d : Params} (h : Regular d) (o : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, (∃ a, g.op = opOf a) ∧ g.inputs.length ≤ 2)
    (w : List (Signal d)) (e : Loss d) (t : ℕ)
    (hw : ∀ x ∈ w, Good e x) (he : Cost e t) :
    ∃ z : Signal d, ∃ u : Loss d,
      Good u z ∧ Cost u (t + gs.length*d.M^2) ∧
      (∀ K, z.pos K = (gs.foldl step (w.map fun x => x.pos K)).getD o false) ∧
      (∀ χ, z.neg χ = (gs.foldl step (w.map fun x => x.neg χ)).getD o false) := by
  classical
  induction gs generalizing w e t with
  | nil =>
    let z := w.getD o (constSig d false)
    refine ⟨z,e,readGood w _ (constGood h e false) hw o,by simpa using he,?_,?_⟩
    · intro K
      exact mapRead (fun x : Signal d => x.pos K) w o _
    · intro χ
      exact mapRead (fun x : Signal d => x.neg χ) w o _
  | cons g gs ih =>
    obtain ⟨⟨a,ha⟩,hlen⟩ := hgs g (by simp)
    let args := g.inputs.map fun i => w.getD i (constSig d false)
    have hargs : ∀ x ∈ args, Good e x := by
      intro x hx
      obtain ⟨i,hi,heq⟩ := List.mem_map.mp hx
      subst x
      exact readGood w _ (constGood h e false) hw i
    let x := args.getD 0 (constSig d a)
    let y := args.getD 1 (constSig d a)
    obtain ⟨F,u,hu,hz⟩ := combine h a e x y
      (readGood args _ (constGood h e a) hargs 0)
      (readGood args _ (constGood h e a) hargs 1)
    let z := combined a F x y
    have hw' : ∀ s ∈ w ++ [z], Good (merge e u) s := by
      intro s hs
      rcases List.mem_append.mp hs with ho | hn
      · exact weaken u (hw s ho)
      · have hh : s = z := by simpa using hn
        exact hh ▸ hz
    have project (f : Signal d → Bool)
        (hf : ∀ b, f (constSig d b) = b)
        (hzf : f z = bop a (f x) (f y)) :
        (w ++ [z]).map f = step (w.map f) g := by
      have hmap : args.map f = g.inputs.map fun i => (w.map f).getD i false := by
        simp only [args, List.map_map]
        apply congrArg (fun v : ℕ → Bool => g.inputs.map v)
        funext i
        simpa [Function.comp_def, hf] using mapRead f w i (constSig d false)
      have hv : f z = g.op.eval (g.inputs.map fun i => (w.map f).getD i false) := by
        have hlen' : (args.map f).length ≤ 2 := by simpa [args] using hlen
        rw [hzf]
        dsimp only [x,y]
        rw [mapRead f args 0 (constSig d a), mapRead f args 1 (constSig d a),
          hf a, padEval a (args.map f) hlen', ← ha, hmap]
      simp [step,hv]
    obtain ⟨s,v,hs,hcost,hp,hn⟩ := ih
      (fun g' hg' => hgs g' (by simp [hg'])) (w ++ [z]) (merge e u)
      (t+d.M^2) hw' (addCost he hu)
    refine ⟨s,v,hs,?_,?_,?_⟩
    · have hh : t + (g::gs).length*d.M^2 = (t+d.M^2)+gs.length*d.M^2 := by
        simp only [List.length_cons, Nat.add_mul, one_mul]
        omega
      rwa [hh]
    · intro K
      simpa only [project (fun b => b.pos K) (fun _ => rfl) rfl,
        List.foldl_cons] using hp K
    · intro χ
      simpa only [project (fun b => b.neg χ) (fun _ => rfl) rfl,
        List.foldl_cons] using hn χ

end Params



/-! ### Inputs: one bit per pair `i < j`, at position `tri j + i` (as in Outside/L_clb_470.lean) -/

def tri (n : ℕ) := n*(n-1)/2

theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  cases n with
  | zero => decide
  | succ n =>
    change ((n+1+1)*(n+1))/2 = ((n+1)*n)/2+(n+1)
    have he : (n+1+1)*(n+1) = (n+1)*n+2*(n+1) := by ring
    rw [he]
    omega

theorem tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b := by
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

theorem row_lt {i j b : ℕ} (hij : i < j) (hjb : j < b) :
    tri j + i < tri b := by
  have hh := tri_mono (show j+1 ≤ b from hjb)
  rw [tri_succ] at hh
  omega

def code {q : ℕ} (z : Fin q × Fin q) : ℕ := tri z.2.val + z.1.val

theorem code_inj {q : ℕ} {z w : Fin q × Fin q}
    (hz : z.1 < z.2) (hw : w.1 < w.2) (he : code z = code w) : z = w := by
  have hz' : z.1.val < z.2.val := hz
  have hw' : w.1.val < w.2.val := hw
  dsimp only [code] at he
  have hj : z.2.val = w.2.val := by
    rcases lt_trichotomy z.2.val w.2.val with hlt | heq | hgt
    · have hh := row_lt hz' hlt
      omega
    · exact heq
    · have hh := row_lt hw' hgt
      omega
  rw [hj] at he
  exact Prod.ext (Fin.ext (Nat.add_left_cancel he)) (Fin.ext hj)

open Classical in
/-- The pair `i < j` with code `k`, if there is one. -/
noncomputable def edgeOf (V k : ℕ) : Option (Edge V) :=
  if h : ∃ z : Fin V × Fin V, z.1 < z.2 ∧ code z = k then some h.choose else none

theorem edgeOf_some {V k : ℕ} {e : Edge V} (h : edgeOf V k = some e) : e.1 < e.2 ∧ code e = k := by
  unfold edgeOf at h
  split at h
  next hex =>
    have : hex.choose = e := Option.some.inj h
    rw [← this]; exact hex.choose_spec
  next => exact absurd h (by simp)

theorem edgeOf_code {V : ℕ} (i j : Fin V) (hij : i < j) : edgeOf V (tri j.val + i.val) = some (i, j) := by
  unfold edgeOf
  have hex : ∃ z : Fin V × Fin V, z.1 < z.2 ∧ code z = tri j.val + i.val := ⟨(i, j), hij, rfl⟩
  rw [dif_pos hex]
  exact congrArg some (code_inj hex.choose_spec.1 hij hex.choose_spec.2)

/-- The graph of a permutation: the pairs `i < j` with `π i = j`. -/
noncomputable def posBits {V : ℕ} (π : Equiv.Perm (Fin V)) (k : Fin (tri V)) : Bool :=
  match edgeOf V k.val with
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_5
  | some e => decide (π e.1 = e.2)
  | none => false

/-- The graph of a colouring: the pairs of the same colour. -/
noncomputable def negBits {V : ℕ} (c : Col V) (k : Fin (tri V)) : Bool :=
  match edgeOf V k.val with
  | some e => decide (c e.1 = c e.2)
  | none => false

private theorem wm__gh_jkivilin_38a0d021_5 : True := trivial

noncomputable def leaf (d : Params) (k : Fin (tri d.V)) : Params.Signal d :=
  match edgeOf d.V k.val with
  | some e => ⟨{{e}}, fun π => decide (π e.1 = e.2), fun c => decide (c e.1 = c e.2)⟩
  | none => ⟨∅, fun _ => false, fun _ => false⟩

theorem leaf_pos (d : Params) (k : Fin (tri d.V)) (π : Equiv.Perm (Fin d.V)) :
    (leaf d k).pos π = posBits π k := by
  unfold leaf posBits
  cases edgeOf d.V k.val <;> rfl

theorem leaf_neg (d : Params) (k : Fin (tri d.V)) (c : Col d.V) : (leaf d k).neg c = negBits c k := by
  unfold leaf negBits
  cases edgeOf d.V k.val <;> rfl

theorem leafGood (d : Params) (h : Params.Regular d) (k : Fin (tri d.V)) :
    Params.Good (Params.zeroLoss d) (leaf d k) := by
  classical
  have htwo := Params.Mtwo d h
  have hs := h.hs
  unfold leaf
  cases he : edgeOf d.V k.val with
  | none =>
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro π _ _ hv; simp at hv
    · rintro c _ ⟨T, hT, -⟩; simp at hT
  | some e =>
    have hlt := (edgeOf_some he).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X hX
      have hX' : X = {e} := by simpa using hX
      rw [hX']
      refine ⟨⟨?_, ?_⟩, by simp; omega⟩
      · intro e' he'
        rw [Finset.mem_singleton.1 he']; exact hlt
      · intro e' he' e'' he'' hne
        rw [Finset.mem_singleton.1 he', Finset.mem_singleton.1 he''] at hne
        exact absurd rfl hne
    · simp; omega
    · intro π _ _ hv
      refine ⟨{e}, by simp, ?_⟩
      intro e' he'
      rw [Finset.mem_singleton.1 he']
      simpa using hv
    · rintro c _ ⟨T, hT, hmono⟩
      have hT' : T = {e} := by simpa using hT
      rw [hT'] at hmono
      have := hmono e (by simp)
      simpa using this

/-- AND and OR gates only, each reading at most two wires (the `Monotone2` of
`Defs/MetaComplexityLgpMono.lean`, restated because that file may not be imported here). -/
def Mono2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem circuitRep (d : Params) (h : Params.Regular d) (D : Circuit) (hm : Mono2 D) :
    ∃ z : Params.Signal d, ∃ e : Params.Loss d,
      Params.Good e z ∧ Params.Cost e (D.size * d.M ^ 2) ∧
      (∀ π, z.pos π = D.eval (List.ofFn (posBits π))) ∧
      (∀ c, z.neg c = D.eval (List.ofFn (negBits c))) := by
  classical
  let w := List.ofFn (leaf d)
  have hw : ∀ x ∈ w, Params.Good (Params.zeroLoss d) x := by
    intro x hx
    obtain ⟨i, he⟩ := List.mem_ofFn.mp hx
    subst x
    exact leafGood d h i
  have hgs : ∀ g ∈ D.gates, (∃ a, g.op = Params.opOf a) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hm g hg
    have hor : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hop
    exact ⟨hor.elim (fun he => ⟨true, he⟩) (fun he => ⟨false, he⟩), hlen⟩
  obtain ⟨z, e, hz, he, hp, hn⟩ := Params.simulation h D.output D.gates hgs w
    (Params.zeroLoss d) 0 hw (by simp [Params.Cost, Params.zeroLoss])
  have hstep : Params.step = fun (ws : List Bool) (g : Gate) =>
      ws ++ [g.op.eval (g.inputs.map fun i => ws[i]?.getD false)] := by
    funext ws g
    simp [Params.step, List.getD]
  refine ⟨z, e, hz, by simpa [Circuit.size] using he, ?_, ?_⟩
  · intro π
    simpa [w, leaf_pos, List.map_ofFn, Circuit.eval, Circuit.wires, hstep,
      Function.comp_def] using hp π
  · intro c
    simpa [w, leaf_neg, List.map_ofFn, Circuit.eval, Circuit.wires, hstep,
      Function.comp_def] using hn c


/-! ### The end of the count -/

open Classical in
/-- An odd number of vertices has the colour `true`. -/
def OddCol (c : Col V) : Prop := (Finset.univ.filter (fun v => c v = true)).card % 2 = 1

open Classical in
theorem flip_parity (c : Col V) (v : Fin V) :
    OddCol (Function.update c v (!(c v))) ↔ ¬ OddCol c := by
  unfold OddCol
  cases hv : c v
  · have : Finset.univ.filter (fun u => Function.update c v (!false) u = true) =
        insert v (Finset.univ.filter (fun u => c u = true)) := by
      ext u
      by_cases hu : u = v
      · subst hu; simp
      · simp [Function.update_of_ne hu, hu]
    rw [this, Finset.card_insert_of_notMem (by simp [hv])]
    omega
  · have : Finset.univ.filter (fun u => Function.update c v (!true) u = true) =
        (Finset.univ.filter (fun u => c u = true)).erase v := by
      ext u
      by_cases hu : u = v
      · subst hu; simp
      · simp [Function.update_of_ne hu, hu]
    have hmem : v ∈ Finset.univ.filter (fun u => c u = true) := by simp [hv]
    have hpos := Finset.card_pos.2 ⟨v, hmem⟩
    rw [this, Finset.card_erase_of_mem hmem]
    omega

open Classical in
/-- At least a fraction `2^-(t+1)` of the colourings is odd with a given matching of `t` edges
monochromatic. -/
theorem odd_mono_count (T : Finset (Edge V)) (hT : IsM T) (hV : 2 * T.card < V) :
    2 ^ V ≤ (Finset.univ.filter (fun c : Col V => OddCol c ∧ MonoF c T)).card * 2 ^ (T.card + 1) := by
  obtain ⟨hlt, hdis⟩ := hT
  have hnd : (T.toList.map Prod.fst).Nodup := by
    apply List.Nodup.map_on _ (Finset.nodup_toList T)
    intro e he e' he' h
    by_contra hne
    exact (hdis e (Finset.mem_toList.1 he) e' (Finset.mem_toList.1 he') hne).1 h
  obtain ⟨v0, hv0⟩ : ∃ v0 : Fin V, ∀ e ∈ T, v0 ≠ e.1 ∧ v0 ≠ e.2 := by
    by_contra hno
    push_neg at hno
    have hsub : (Finset.univ : Finset (Fin V)) ⊆ T.image Prod.fst ∪ T.image Prod.snd := by
      intro v _
      obtain ⟨e, he, h⟩ := hno v
      by_cases h1 : v = e.1
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, h1.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, he, (h h1).symm⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (T.image Prod.fst) (T.image Prod.snd)
    have h3 := Finset.card_image_le (s := T) (f := Prod.fst)
    have h4 := Finset.card_image_le (s := T) (f := Prod.snd)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hsnd : ∀ e ∈ T, ∀ e' ∈ T.toList, e'.1 ≠ e.2 := by
    intro e he e' he' h
    have he'' := Finset.mem_toList.1 he'
    by_cases hee : e' = e
    · rw [hee] at h; exact absurd h (ne_of_lt (hlt e he))
    · exact (hdis e' he'' e he hee).2.1 h
  have hmono : ∀ c : Col V, MonoF (fixB T.toList c) T := by
    intro c e he
    rw [fixB_on T.toList c hnd e (Finset.mem_toList.2 he), fixB_off T.toList c e.2 (hsnd e he)]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Col V → Col V, Φ = fun c =>
      if OddCol (fixB T.toList c) then fixB T.toList c
      else Function.update (fixB T.toList c) v0 (!(fixB T.toList c v0)) := ⟨_, rfl⟩
  have hΦv : ∀ (c : Col V) (v : Fin V), v ≠ v0 → Φ c v = fixB T.toList c v := by
    intro c v hv
    rw [hΦ]
    by_cases h : OddCol (fixB T.toList c)
    · simp only [if_pos h]
    · simp only [if_neg h, Function.update_of_ne hv]
  have hΦgood : ∀ c : Col V, OddCol (Φ c) ∧ MonoF (Φ c) T := by
    intro c
    constructor
    · rw [hΦ]
      by_cases h : OddCol (fixB T.toList c)
      · simp only [if_pos h]; exact h
      · simp only [if_neg h]; exact (flip_parity _ v0).2 h
    · intro e he
      rw [hΦv c e.1 (Ne.symm (hv0 e he).1), hΦv c e.2 (Ne.symm (hv0 e he).2)]
      exact hmono c e he
  have hmaps : ∀ c ∈ (Finset.univ : Finset (Col V)),
      (Φ c, (fun i : Fin T.toList.length => c (T.toList.get i).1), c v0) ∈
        (Finset.univ.filter (fun c : Col V => OddCol c ∧ MonoF c T)) ×ˢ
          ((Finset.univ : Finset (Fin T.toList.length → Bool)) ×ˢ (Finset.univ : Finset Bool)) := by
    intro c _
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact hΦgood c
  have hinj : Set.InjOn (fun c : Col V =>
      (Φ c, (fun i : Fin T.toList.length => c (T.toList.get i).1), c v0))
      ((Finset.univ : Finset (Col V)) : Set (Col V)) := by
    intro c _ c' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    funext v
    by_cases hv : ∃ e ∈ T.toList, e.1 = v
    · obtain ⟨e, he, rfl⟩ := hv
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
      exact congrFun h2 i
    · push_neg at hv
      by_cases hv0' : v = v0
      · rw [hv0']; exact h3
      · have := congrFun h1 v
        rw [hΦv c v hv0', hΦv c' v hv0', fixB_off _ c v hv, fixB_off _ c' v hv] at this
        exact this
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_product] at this
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Fintype.card_fin, Finset.length_toList] at this
  rw [pow_succ]
  calc 2 ^ V ≤ _ := this
    _ = _ := by ring

open Classical in
/-- **The floor, with the parameters still free.** -/
theorem floor_abs (d : Params) (h : Params.Regular d) (D : Circuit) (hm : Mono2 D)
    (hV : 2 * d.s < d.V) (hPM : (PMs d.V).Nonempty)
    (hp : ∀ π ∈ PMs d.V, D.eval (List.ofFn (posBits π)) = true)
    (hn : ∀ c : Col d.V, OddCol c → D.eval (List.ofFn (negBits c)) = false) :
    d.w ^ (d.s + 1) ≤ D.size * d.M ^ 2 ∨
      2 ^ (d.s * d.q) ≤ D.size * d.M ^ 2 * ((2 ^ d.s - 1) ^ d.q * 2 ^ (d.s + 1)) := by
  obtain ⟨z, e, hz, hcost, hpos, hneg⟩ := circuitRep d h D hm
  by_cases hfam : z.fam = ∅
  · left
    have hsub : PMs d.V ⊆ e.pos := by
      intro π hπ
      by_contra hne
      obtain ⟨T, hT, -⟩ := hz.2.2.1 π hπ hne (by rw [hpos]; exact hp π hπ)
      rw [hfam] at hT
      simp at hT
    have h1 := Nat.mul_le_mul_left (d.w ^ (d.s + 1)) (Finset.card_le_card hsub)
    have h2 := h1.trans hcost.1
    exact Nat.le_of_mul_le_mul_right h2 (Finset.card_pos.2 hPM)
  · right
    obtain ⟨T, hT⟩ := Finset.nonempty_iff_ne_empty.2 hfam
    obtain ⟨hTM, hTc⟩ := hz.1 T hT
    have hsub : (Finset.univ.filter (fun c : Col d.V => OddCol c ∧ MonoF c T)) ⊆ e.neg := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      by_contra hne
      have h1 := hz.2.2.2 c hne ⟨T, hT, hc.2⟩
      rw [hneg, hn c hc.1] at h1
      simp at h1
    have h1 := odd_mono_count T hTM (by omega)
    have h2 := Finset.card_le_card hsub
    have h3 : 2 ^ (T.card + 1) ≤ 2 ^ (d.s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := hcost.2
    unfold Params.K at h4
    have h5 : 2 ^ d.V ≤ e.neg.card * 2 ^ (d.s + 1) :=
      h1.trans (Nat.mul_le_mul h2 h3)
    have h6 : 2 ^ (d.s * d.q) * 2 ^ d.V ≤
        (D.size * d.M ^ 2 * ((2 ^ d.s - 1) ^ d.q * 2 ^ (d.s + 1))) * 2 ^ d.V := by
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_6
      calc 2 ^ (d.s * d.q) * 2 ^ d.V ≤ 2 ^ (d.s * d.q) * (e.neg.card * 2 ^ (d.s + 1)) :=
            Nat.mul_le_mul_left _ h5
        _ = (2 ^ (d.s * d.q) * e.neg.card) * 2 ^ (d.s + 1) := by ring
        _ ≤ (D.size * d.M ^ 2 * ((2 ^ d.s - 1) ^ d.q * 2 ^ d.V)) * 2 ^ (d.s + 1) :=
            Nat.mul_le_mul_right _ h4
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h6 (by positivity)

/-! ### The arithmetic -/

theorem bern (b : ℕ) : ∀ n, b ^ n * (b + n) ≤ (b + 1) ^ n * b := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc b ^ (n + 1) * (b + (n + 1)) = b ^ n * (b * b + b * n + b) := by ring
      _ ≤ b ^ n * ((b + 1) * (b + n)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (b + 1) * (b ^ n * (b + n)) := by ring
      _ ≤ (b + 1) * ((b + 1) ^ n * b) := Nat.mul_le_mul_left _ ih
      _ = (b + 1) ^ (n + 1) * b := by ring

private theorem wm__gh_jkivilin_38a0d021_6 : True := trivial

theorem strictStep (b : ℕ) (hb : 0 < b) : 2 * b ^ (b + 1) < (b + 1) ^ (b + 1) := by
  have h := bern b (b + 1)
  have h1 : (2 * b ^ (b + 1)) * b < b ^ (b + 1) * (b + (b + 1)) := by
    have hp : 0 < b ^ (b + 1) := by positivity
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right (h1.trans_le h)

theorem poly_exp (P d : ℕ) : ∃ L0, ∀ L, L0 ≤ L → P * (L + 1) ^ d < 2 ^ L := by
  obtain ⟨e, he⟩ : ∃ e, e = d + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P * (2 * e) ^ e := ⟨_, rfl⟩
  refine ⟨2 * e * Q, ?_⟩
  intro L hL
  obtain ⟨x, hx⟩ : ∃ x, x = L / (2 * e) := ⟨_, rfl⟩
  have he0 : 0 < 2 * e := by omega
  have hxQ : Q ≤ x := by
    rw [hx, Nat.le_div_iff_mul_le he0]
    calc Q * (2 * e) = 2 * e * Q := Nat.mul_comm _ _
      _ ≤ L := hL
  have h1 : L + 1 ≤ 2 * e * (x + 1) := by
    have := Nat.lt_mul_div_succ L he0
    rw [← hx] at this
    omega
  have h2 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
  have h3 : 2 * e * x ≤ L := by
    rw [hx]; exact Nat.mul_div_le L (2 * e)
  have h4 : (L + 1) ^ d ≤ (2 * e) ^ e * 2 ^ (x * e) := by
    calc (L + 1) ^ d ≤ (L + 1) ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (2 * e * 2 ^ x) ^ e :=
          Nat.pow_le_pow_left (h1.trans (Nat.mul_le_mul_left _ h2)) e
      _ = (2 * e) ^ e * 2 ^ (x * e) := by rw [mul_pow, ← pow_mul]
  have h5 : Q < 2 ^ (x * e) := by
    calc Q ≤ x := hxQ
      _ < 2 ^ x := Nat.lt_two_pow_self
      _ ≤ 2 ^ (x * e) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right x (by omega))
  calc P * (L + 1) ^ d ≤ P * ((2 * e) ^ e * 2 ^ (x * e)) := Nat.mul_le_mul_left _ h4
    _ = Q * 2 ^ (x * e) := by rw [hQ]; ring
    _ < 2 ^ (x * e) * 2 ^ (x * e) := Nat.mul_lt_mul_of_pos_right h5 (by positivity)
    _ = 2 ^ (2 * e * x) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h3

theorem key2 (s t : ℕ) (hs : 0 < s) : 2 ^ t * (2 ^ s - 1) ^ (2 ^ s * t) ≤ 2 ^ (s * (2 ^ s * t)) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ s = m + 1 := ⟨2 ^ s - 1, by have := Nat.one_le_two_pow (n := s); omega⟩
  have hm0 : 0 < m := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    omega
  have h1 := (strictStep m hm0).le
  have h2 := Nat.pow_le_pow_left h1 t
  rw [hm]
  simp only [Nat.add_sub_cancel]
  calc 2 ^ t * m ^ ((m + 1) * t) = (2 * m ^ (m + 1)) ^ t := by rw [mul_pow, ← pow_mul]
    _ ≤ ((m + 1) ^ (m + 1)) ^ t := h2
    _ = (2 ^ s) ^ ((m + 1) * t) := by rw [hm, ← pow_mul]
    _ = 2 ^ (s * ((m + 1) * t)) := by rw [← pow_mul]

/-- A perfect matching on `2 n` vertices. -/
theorem pms_nonempty (n : ℕ) : (PMs (2 * n)).Nonempty := by
  classical
  have hlt : ∀ v : Fin (2 * n), (if v.val % 2 = 0 then v.val + 1 else v.val - 1) < 2 * n := by
    intro v
    have := v.isLt
    split <;> omega
  have hinv : Function.Involutive (fun v : Fin (2 * n) =>
      (⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, hlt v⟩ : Fin (2 * n))) := by
    intro v
    apply Fin.ext
    simp only
    split <;> split <;> omega
  refine ⟨hinv.toPerm _, ?_⟩
  simp only [PMs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro v hv
    have := congrArg Fin.val hv
    simp only [Function.Involutive.coe_toPerm] at this
    split at this <;> omega
  · intro v
    exact hinv v

/-- **Without NOT gates: more than `n^k` gates, for every `k` and all large `n`.** A circuit of AND and
OR gates of fan-in two on the pairs of `2 n` vertices that accepts every perfect matching and rejects
every graph of a colouring with an odd number of vertices of each colour. -/
theorem floor_poly (k : ℕ) : ∃ n0, ∀ n, n0 ≤ n → ∀ D : Circuit, Mono2 D →
    (∀ π ∈ PMs (2 * n), D.eval (List.ofFn (posBits π)) = true) →
    (∀ c : Col (2 * n), OddCol c → D.eval (List.ofFn (negBits c)) = false) → n ^ k < D.size := by
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * k + 2 := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = 2 ^ s * (k + s + 1) := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = c0 + 4 * s ^ 2 * c0 ^ 2 + 2 := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := poly_exp ((s * C1) ^ (2 * s) * 2 ^ (s + 1)) (4 * s)
  refine ⟨max (2 ^ L0) (2 * s + 1), ?_⟩
  intro n hn D hm hp hneg
  by_contra hlt
  push_neg at hlt
  have hn1 : 2 ^ L0 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 * s + 1 ≤ n := (le_max_right _ _).trans hn
  have hs0 : 0 < s := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 n := ⟨_, rfl⟩
  have hLle : 2 ^ L ≤ n := by rw [hL]; exact Nat.pow_log_le_self 2 (by omega)
  have hLlt : n < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hLL0 : L0 ≤ L := by
    by_contra h
    have : 2 ^ (L + 1) ≤ 2 ^ L0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hbig := hL0 L hLL0
  obtain ⟨y, hy⟩ : ∃ y, y = L + 1 := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = (k + s + 1) * y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ s * t := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p, p = q + (2 * s * q) ^ 2 + 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Params, d = ⟨2 * n, s, p, q, 2 * n - 2 * s - 1⟩ := ⟨_, rfl⟩
  have hreg : Params.Regular d := by
    rw [hd]
    refine ⟨hs0, by show 2 ≤ p; omega, ?_, by show 2 * n - 2 * s - 1 + 2 * (s + 1) ≤ 2 * n + 1; omega⟩
    intro q' hq'
    show q' + (2 * s * q') ^ 2 < p
    have hq'' : q' < q := hq'
    have : (2 * s * q') ^ 2 ≤ (2 * s * q) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 2
    omega
  have hq' : q = c0 * y := by rw [hq, ht, hc0]; ring
  have hp_le : p ≤ C1 * y ^ 2 := by
    have h1 : y ≤ y ^ 2 := by nlinarith
    have h2 : (2 * s * q) ^ 2 = 4 * s ^ 2 * c0 ^ 2 * y ^ 2 := by rw [hq']; ring
    have h3 : c0 * y ≤ c0 * y ^ 2 := Nat.mul_le_mul_left _ h1
    have h4 : C1 * y ^ 2 = c0 * y ^ 2 + 4 * s ^ 2 * c0 ^ 2 * y ^ 2 + 2 * y ^ 2 := by rw [hC1]; ring
    rw [hpdef, h2, hq', h4]
    omega
  have hM2 : d.M ^ 2 ≤ (s * C1) ^ (2 * s) * y ^ (4 * s) := by
    have e1 : d.M ^ 2 = (s * p) ^ (2 * s) := by
      rw [hd]; show ((s * p) ^ s) ^ 2 = _
      ring
    rw [e1]
    calc (s * p) ^ (2 * s) ≤ (s * (C1 * y ^ 2)) ^ (2 * s) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hp_le) _
      _ = (s * C1) ^ (2 * s) * y ^ (4 * s) := by
          rw [← Nat.mul_assoc, mul_pow, ← pow_mul]; congr 2; ring
  have hX : d.M ^ 2 * 2 ^ (s + 1) < n := by
    calc d.M ^ 2 * 2 ^ (s + 1) ≤ (s * C1) ^ (2 * s) * y ^ (4 * s) * 2 ^ (s + 1) :=
          Nat.mul_le_mul_right _ hM2
      _ = (s * C1) ^ (2 * s) * 2 ^ (s + 1) * (L + 1) ^ (4 * s) := by rw [hy]; ring
      _ < 2 ^ L := hbig
      _ ≤ n := hLle
  have hMn : d.M ^ 2 < n := by
    have : d.M ^ 2 * 1 ≤ d.M ^ 2 * 2 ^ (s + 1) := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    omega
  have hn0 : 0 < n := by omega
  have hV : 2 * d.s < d.V := by rw [hd]; show 2 * s < 2 * n; omega
  have hPM : (PMs d.V).Nonempty := by rw [hd]; exact pms_nonempty n
  have hp' : ∀ π ∈ PMs d.V, D.eval (List.ofFn (posBits π)) = true := by rw [hd]; exact hp
  have hn' : ∀ c : Col d.V, OddCol c → D.eval (List.ofFn (negBits c)) = false := by rw [hd]; exact hneg
  have hds : d.s = s := by rw [hd]
  have hdq : d.q = q := by rw [hd]
  have hdw : d.w = 2 * n - 2 * s - 1 := by rw [hd]
  rcases floor_abs d hreg D hm hV hPM hp' hn' with h1 | h2
  · rw [hds, hdw] at h1
    have hw : n ≤ 2 * n - 2 * s - 1 := by omega
    have h3 : n ^ (s + 1) ≤ D.size * d.M ^ 2 := (Nat.pow_le_pow_left hw _).trans h1
    have h4 : D.size * d.M ^ 2 < n ^ k * n := by
      calc D.size * d.M ^ 2 ≤ n ^ k * d.M ^ 2 := Nat.mul_le_mul_right _ hlt
        _ < n ^ k * n := Nat.mul_lt_mul_of_pos_left hMn (by positivity)
    have h5 : n ^ k * n ≤ n ^ (s + 1) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right hn0 (by omega)
    omega
  · rw [hds, hdq] at h2
    have h3 := key2 s t hs0
    rw [← hq] at h3
    have h4 : 2 ^ t * (2 ^ s - 1) ^ q ≤ (D.size * d.M ^ 2 * 2 ^ (s + 1)) * (2 ^ s - 1) ^ q := by
      calc 2 ^ t * (2 ^ s - 1) ^ q ≤ 2 ^ (s * q) := h3
        _ ≤ D.size * d.M ^ 2 * ((2 ^ s - 1) ^ q * 2 ^ (s + 1)) := h2
        _ = _ := by ring
    have hm0 : 0 < (2 ^ s - 1) ^ q := by
      apply Nat.pow_pos
      have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs0
      omega
    have h5 : 2 ^ t ≤ D.size * d.M ^ 2 * 2 ^ (s + 1) := Nat.le_of_mul_le_mul_right h4 hm0
    have h6 : D.size * d.M ^ 2 * 2 ^ (s + 1) < n ^ k * n := by
      calc D.size * d.M ^ 2 * 2 ^ (s + 1) = D.size * (d.M ^ 2 * 2 ^ (s + 1)) := by ring
        _ ≤ n ^ k * (d.M ^ 2 * 2 ^ (s + 1)) := Nat.mul_le_mul_right _ hlt
        _ < n ^ k * n := Nat.mul_lt_mul_of_pos_left hX (by positivity)
    have h7 : n ^ k * n ≤ 2 ^ t := by
      have e1 : 2 ^ t = (2 ^ (L + 1)) ^ (k + s + 1) := by rw [ht, hy, ← pow_mul]; congr 1; ring
      rw [e1, ← pow_succ]
      calc n ^ (k + 1) ≤ n ^ (k + s + 1) := Nat.pow_le_pow_right hn0 (by omega)
        _ ≤ (2 ^ (L + 1)) ^ (k + s + 1) := Nat.pow_le_pow_left hLlt.le _
    omega


/-! ### The function EVEN: every connected component has an even number of vertices -/

def gAdj (x : Fin (tri V) → Bool) (u v : Fin V) : Prop :=
  ∃ k : Fin (tri V), x k = true ∧ ∃ e, edgeOf V k.val = some e ∧
    ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))

/-- The graph with the edges that are switched on. -/
def graphOf (x : Fin (tri V) → Bool) : SimpleGraph (Fin V) where
  Adj := gAdj x
  symm := ⟨by
    rintro u v ⟨k, hk, e, he, h⟩
    exact ⟨k, hk, e, he, h.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨k, hk, e, he, h⟩
    have := (edgeOf_some he).1
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this <;> exact lt_irrefl _ this⟩

open Classical in
/-- Every connected component has an even number of vertices. -/
noncomputable def EVEN (V : ℕ) (x : Fin (tri V) → Bool) : Bool :=
  decide (∀ v : Fin V, Even (Finset.univ.filter (fun u => (graphOf x).Reachable v u)).card)

theorem adj_of_lt (x : Fin (tri V) → Bool) {u v : Fin V} (huv : u < v) :
    (graphOf x).Adj u v ↔ x ⟨tri v.val + u.val, row_lt huv v.isLt⟩ = true := by
  constructor
  · rintro ⟨k, hk, e, he, h⟩
    have hs := edgeOf_some he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : k = ⟨tri v.val + u.val, row_lt huv v.isLt⟩ := by
        apply Fin.ext
        have hc : code e = tri e.2.val + e.1.val := rfl
        show k.val = tri v.val + u.val
        rw [← hs.2, hc, h1, h2]
      rw [← this]; exact hk
    · rw [h1, h2] at hs
      exact absurd hs.1 (lt_asymm huv)
  · intro h
    exact ⟨_, h, (u, v), edgeOf_code u v huv, Or.inl ⟨rfl, rfl⟩⟩

theorem adj_pos {π : Equiv.Perm (Fin V)} (hπ : π ∈ PMs V) (u v : Fin V) :
    (graphOf (posBits π)).Adj u v ↔ π u = v := by
  classical
  simp only [PMs, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
  obtain ⟨hfp, hinv⟩ := hπ
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_7
  have key : ∀ a b : Fin V, a < b → ((graphOf (posBits π)).Adj a b ↔ π a = b) := by
    intro a b hab
    rw [adj_of_lt _ hab]
    simp [posBits, edgeOf_code a b hab]
  rcases lt_trichotomy u v with h | h | h
  · exact key u v h
  · subst h
    constructor
    · intro h; exact absurd h (SimpleGraph.irrefl _)
    · intro h; exact absurd h (hfp u)
  · rw [(graphOf (posBits π)).adj_comm, key v u h]
    constructor
    · intro h'; rw [← h', hinv]
    · intro h'; rw [← h', hinv]

private theorem wm__gh_jkivilin_38a0d021_7 : True := trivial

theorem adj_neg (c : Col V) (u v : Fin V) :
    (graphOf (negBits c)).Adj u v ↔ u ≠ v ∧ c u = c v := by
  have key : ∀ a b : Fin V, a < b → ((graphOf (negBits c)).Adj a b ↔ c a = c b) := by
    intro a b hab
    rw [adj_of_lt _ hab]
    simp [negBits, edgeOf_code a b hab]
  rcases lt_trichotomy u v with h | h | h
  · rw [key u v h]; exact ⟨fun h' => ⟨ne_of_lt h, h'⟩, fun h' => h'.2⟩
  · subst h
    constructor
    · intro h; exact absurd h (SimpleGraph.irrefl _)
    · intro h; exact absurd rfl h.1
  · rw [(graphOf (negBits c)).adj_comm, key v u h]
    exact ⟨fun h' => ⟨ne_of_gt h, h'.symm⟩, fun h' => h'.2.symm⟩

open Classical in
theorem even_pos {π : Equiv.Perm (Fin V)} (hπ : π ∈ PMs V) : EVEN V (posBits π) = true := by
  have hπ' := hπ
  simp only [PMs, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
  obtain ⟨hfp, hinv⟩ := hπ'
  have hreach : ∀ v u : Fin V, (graphOf (posBits π)).Reachable v u ↔ u = v ∨ u = π v := by
    intro v u
    constructor
    · intro h
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact Or.inl rfl
      | tail _ hadj ih =>
        rw [adj_pos hπ] at hadj
        rcases ih with h1 | h1
        · rw [h1] at hadj; exact Or.inr hadj.symm
        · rw [h1, hinv] at hadj; exact Or.inl hadj.symm
    · rintro (h | h)
      · rw [h]
      · rw [h]; exact ((adj_pos hπ v (π v)).2 rfl).reachable
  unfold EVEN
  rw [decide_eq_true_eq]
  intro v
  have : Finset.univ.filter (fun u => (graphOf (posBits π)).Reachable v u) = {v, π v} := by
    ext u
    simp [hreach]
  rw [this, Finset.card_pair (Ne.symm (hfp v))]
  exact ⟨1, rfl⟩

open Classical in
theorem even_neg (c : Col V) (hc : OddCol c) : EVEN V (negBits c) = false := by
  have hreach : ∀ v u : Fin V, (graphOf (negBits c)).Reachable v u ↔ c u = c v := by
    intro v u
    constructor
    · intro h
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | tail _ hadj ih =>
        rw [adj_neg] at hadj
        rw [← hadj.2, ih]
    · intro h
      by_cases huv : v = u
      · rw [huv]
      · exact ((adj_neg c v u).2 ⟨huv, h.symm⟩).reachable
  unfold OddCol at hc
  have hne : (Finset.univ.filter (fun v => c v = true)).Nonempty := by
    apply Finset.card_pos.1
    omega
  obtain ⟨v, hv⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  unfold EVEN
  rw [decide_eq_false_iff_not]
  intro h
  have h1 := h v
  have : Finset.univ.filter (fun u => (graphOf (negBits c)).Reachable v u) =
      Finset.univ.filter (fun u => c u = true) := by
    ext u
    simp [hreach, hv]
  rw [this, Nat.even_iff] at h1
  omega

/-- **EVEN needs more than `n^k` AND/OR gates**, for every `k` and all large `n` (`2 n` vertices). -/
theorem even_hard (k : ℕ) : ∃ n0, ∀ n, n0 ≤ n → ∀ D : Circuit, Mono2 D →
    (∀ x : Fin (tri (2 * n)) → Bool, D.eval (List.ofFn x) = EVEN (2 * n) x) → n ^ k < D.size := by
  obtain ⟨n0, h⟩ := floor_poly k
  refine ⟨n0, fun n hn D hm hD => h n hn D hm ?_ ?_⟩
  · intro π hπ
    rw [hD, even_pos hπ]
  · intro c hc
    rw [hD, even_neg c hc]

theorem graphOf_mono {x y : Fin (tri V) → Bool} (h : ∀ k, x k = true → y k = true) :
    graphOf x ≤ graphOf y := by
  rintro u v ⟨k, hk, e, he, huv⟩
  exact ⟨k, h k hk, e, he, huv⟩

open Classical in
/-- EVEN is monotone: more edges join components, and a union of even components is even. -/
theorem even_mono {x y : Fin (tri V) → Bool} (h : ∀ k, x k = true → y k = true)
    (hx : EVEN V x = true) : EVEN V y = true := by
  unfold EVEN at hx ⊢
  rw [decide_eq_true_eq] at hx ⊢
  intro v
  have hle := graphOf_mono h
  obtain ⟨cl, hcl⟩ : ∃ cl : Fin V → Finset (Fin V),
      cl = fun u => Finset.univ.filter (fun w => (graphOf x).Reachable u w) := ⟨_, rfl⟩
  rw [Finset.card_eq_sum_card_image cl]
  apply Finset.even_sum
  intro K hK
  obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.1 hK
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu0
  have : (Finset.univ.filter (fun u => (graphOf y).Reachable v u)).filter (fun a => cl a = cl u0) =
      cl u0 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h2⟩
      rw [← h2, hcl]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact SimpleGraph.Reachable.refl _
    · intro hu
      rw [hcl] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨hu0.trans (hu.mono hle), ?_⟩
      rw [hcl]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hw => hu.trans hw, fun hw => hu.symm.trans hw⟩
  rw [this, hcl]
  exact hx u0


/-! ### A kit for small circuits: one list of gates that has every function of a set on some wire -/


abbrev CFn (n : ℕ) := (Fin n → Bool) → Bool

def ckRun (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem ckRun_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    ckRun (gs ++ [g]) w = ckRun gs w ++ [g.op.eval (g.inputs.map fun i => (ckRun gs w).getD i false)] := by
  simp [ckRun, List.foldl_append]

theorem ckRun_length (gs : List Gate) (w : List Bool) : (ckRun gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [ckRun]
  | append_singleton gs g ih => rw [ckRun_snoc]; simp [ih]; omega

def Avail (B : Set GateOp) (n s : ℕ) (S : Set (CFn n)) : Prop :=
  ∃ gs : List Gate, gs.length ≤ s ∧ (∀ g ∈ gs, g.op ∈ B ∧ g.inputs.length ≤ 2) ∧
    (∀ (j : ℕ) (h : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j) ∧
    ∀ f ∈ S, ∃ i < n + gs.length, ∀ x : Fin n → Bool, (ckRun gs (List.ofFn x)).getD i false = f x

variable {B : Set GateOp} {n s : ℕ} {S : Set (CFn n)}

theorem Avail.weaken {s' : ℕ} {S' : Set (CFn n)} (h : Avail B n s S) (hs : s ≤ s') (hS : S' ⊆ S) : Avail B n s' S' := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  exact ⟨gs, h1.trans hs, h2, h3, fun f hf => h4 f (hS hf)⟩

theorem Avail.inputs (B : Set GateOp) (n : ℕ) : Avail B n 0 {f | ∃ i : Fin n, f = fun x => x i} := by
  refine ⟨[], le_rfl, by simp, by simp, ?_⟩
  rintro f ⟨i, rfl⟩
  exact ⟨i, by simp, fun x => by simp [ckRun, List.getD_eq_getElem?_getD]⟩

/-- One more gate, reading wires that carry the functions listed in `l`. -/
theorem Avail.gate (h : Avail B n s S) (op : GateOp) (hop : op ∈ B) (l : List (CFn n)) (hl : l.length ≤ 2)
    (hlS : ∀ f ∈ l, f ∈ S) : Avail B n (s + 1) (insert (fun x => op.eval (l.map fun f => f x)) S) := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  choose! wire w1 w2 using h4
  let g : Gate := ⟨op, l.map wire⟩
  have old (i : ℕ) (hi : i < n + gs.length) (x : Fin n → Bool) :
      (ckRun (gs ++ [g]) (List.ofFn x)).getD i false = (ckRun gs (List.ofFn x)).getD i false := by
    rw [ckRun_snoc, List.getD_append _ _ _ _ (by rw [ckRun_length]; simpa using hi)]
  refine ⟨gs ++ [g], by simp; omega, ?_, ?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h | h
    · exact h2 g' h
    · rw [List.mem_singleton.mp h]
      exact ⟨hop, by simpa [g] using hl⟩
  · intro j hj i hi
    rcases Nat.lt_or_ge j gs.length with hjl | hjl
    · rw [List.getElem_append_left hjl] at hi
      exact h3 j hjl i hi
    · have e : j = gs.length := by simp at hj; omega
      subst e
      simp only [List.getElem_concat_length, g, List.mem_map] at hi
      obtain ⟨f, hf, rfl⟩ := hi
      exact w1 f (hlS f hf)
  · rintro f (rfl | hf)
    · refine ⟨n + gs.length, by simp, fun x => ?_⟩
      rw [ckRun_snoc, List.getD_append_right _ _ _ _ (by rw [ckRun_length]; simp)]
      simp only [ckRun_length, List.length_ofFn, Nat.sub_self, List.getD_cons_zero, g, List.map_map]
      congr 1
      exact List.map_congr_left fun f hf => w2 f (hlS f hf) x
    · exact ⟨wire f, by have := w1 f hf; simp; omega, fun x => by rw [old _ (w1 f hf), w2 f hf]⟩

theorem Avail.and (h : Avail B n s S) (hB : GateOp.and ∈ B) {f g : CFn n} (hf : f ∈ S) (hg : g ∈ S) :
    Avail B n (s + 1) (insert (fun x => f x && g x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.and hB [f, g] (by simp) (by simp [hf, hg])

theorem Avail.or (h : Avail B n s S) (hB : GateOp.or ∈ B) {f g : CFn n} (hf : f ∈ S) (hg : g ∈ S) :
    Avail B n (s + 1) (insert (fun x => f x || g x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.or hB [f, g] (by simp) (by simp [hf, hg])

theorem Avail.not (h : Avail B n s S) (hB : GateOp.not ∈ B) {f : CFn n} (hf : f ∈ S) :
    Avail B n (s + 1) (insert (fun x => !f x) S) := by
  simpa [GateOp.eval] using h.gate GateOp.not hB [f] (by simp) (by simp [hf])

theorem Avail.true (h : Avail B n s S) (hB : GateOp.and ∈ B) : Avail B n (s + 1) (insert (fun _ => Bool.true) S) := by
  simpa [GateOp.eval] using h.gate GateOp.and hB [] (by simp) (by simp)

theorem Avail.false (h : Avail B n s S) (hB : GateOp.or ∈ B) : Avail B n (s + 1) (insert (fun _ => Bool.false) S) := by
  simpa [GateOp.eval] using h.gate GateOp.or hB [] (by simp) (by simp)

/-- Repeat a step of fixed cost. -/
theorem Avail.iterate (A : ℕ → Set (CFn n)) (c m : ℕ) (h : Avail B n s (A 0))
    (step : ∀ k < m, ∀ s, Avail B n s (A k) → Avail B n (s + c) (A (k + 1))) : Avail B n (s + m * c) (A m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have := step m (by omega) _ (ih fun k hk => step k (by omega))
    rwa [show s + (m + 1) * c = s + m * c + c by ring]

/-- AND of f and a list: one gate per list entry. -/
theorem Avail.andList (h : Avail B n s S) (hB : GateOp.and ∈ B) (l : List (CFn n)) (f : CFn n) (hf : f ∈ S)
    (hl : ∀ g ∈ l, g ∈ S) : Avail B n (s + l.length) (insert (fun x => f x && l.all fun g => g x) S) := by
  induction l generalizing f s S with
  | nil => simpa using h.weaken le_rfl (Set.insert_subset hf subset_rfl)
  | cons g l ih =>
    have h1 := h.and hB hf (hl g (by simp))
    have h2 := ih h1 _ (Set.mem_insert _ _) fun g' hg' => Set.mem_insert_of_mem _ (hl g' (by simp [hg']))
    refine h2.weaken (by simp; omega) ?_
    refine Set.insert_subset_iff.mpr ⟨?_, fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)⟩
    convert Set.mem_insert _ _ using 1
    funext x
    simp [Bool.and_assoc]

/-- OR of f and a list: one gate per list entry. -/
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_8
theorem Avail.orList (h : Avail B n s S) (hB : GateOp.or ∈ B) (l : List (CFn n)) (f : CFn n) (hf : f ∈ S)
    (hl : ∀ g ∈ l, g ∈ S) : Avail B n (s + l.length) (insert (fun x => f x || l.any fun g => g x) S) := by
  induction l generalizing f s S with
  | nil => simpa using h.weaken le_rfl (Set.insert_subset hf subset_rfl)
  | cons g l ih =>
    have h1 := h.or hB hf (hl g (by simp))
    have h2 := ih h1 _ (Set.mem_insert _ _) fun g' hg' => Set.mem_insert_of_mem _ (hl g' (by simp [hg']))
    refine h2.weaken (by simp; omega) ?_
    refine Set.insert_subset_iff.mpr ⟨?_, fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)⟩
    convert Set.mem_insert _ _ using 1
    funext x
    simp [Bool.or_assoc]

/-- How many of the listed functions are true. -/

theorem Avail.circuit (h : Avail B n s S) {f : CFn n} (hf : f ∈ S) :
    ∃ C : Circuit, C.size ≤ s ∧ (∀ g ∈ C.gates, g.op ∈ B ∧ g.inputs.length ≤ 2) ∧ C.output < n + C.size ∧
      (∀ (j : ℕ) (h : j < C.gates.length), ∀ i ∈ C.gates[j].inputs, i < n + j) ∧ ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨gs, h1, h2, h3, h4⟩ := h
  obtain ⟨i, hi, hx⟩ := h4 f hf
  exact ⟨⟨gs, i⟩, h1, h2, hi, h3, hx⟩

private theorem wm__gh_jkivilin_38a0d021_8 : True := trivial

theorem Avail.hasCircuitSize (h : Avail {GateOp.and, GateOp.or, GateOp.not} n s S) {f : CFn n} (hf : f ∈ S) :
    PEqualNP.MetaComplexity.HasCircuitSize n f s := by
  obtain ⟨C, h1, h2, _, _, h5⟩ := h.circuit hf
  exact ⟨C, h2, h1, h5⟩


/-! ### EVEN with NOT gates: the semantics of the circuit -/

open Classical in
noncomputable def adjB (x : Fin (tri V) → Bool) (u w : Fin V) : Bool := decide ((graphOf x).Adj u w)

/-- Walks of length at most `t`. -/
noncomputable def reachB : ℕ → (Fin (tri V) → Bool) → Fin V → Fin V → Bool
  | 0, _, u, v => decide (u = v)
  | t + 1, x, u, v => reachB t x u v || (List.finRange V).any (fun w => adjB x u w && reachB t x w v)

theorem reachB_sound (x : Fin (tri V) → Bool) : ∀ (t : ℕ) (u v : Fin V), reachB t x u v = true →
    (graphOf x).Reachable u v := by
  intro t
  induction t with
  | zero =>
    intro u v h
    simp only [reachB, decide_eq_true_eq] at h
    rw [h]
  | succ t ih =>
    intro u v h
    simp only [reachB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨w, -, h1, h2⟩
    · exact ih u v h
    · have : (graphOf x).Adj u w := by simpa [adjB] using h1
      exact this.reachable.trans (ih w v h2)

theorem reachB_le (x : Fin (tri V) → Bool) (u v : Fin V) : ∀ (t t' : ℕ), t ≤ t' →
    reachB t x u v = true → reachB t' x u v = true := by
  intro t t' h
  induction h with
  | refl => exact fun h => h
  | step _ ih =>
    intro h1
    simp only [reachB, Bool.or_eq_true]
    exact Or.inl (ih h1)

theorem reachB_walk (x : Fin (tri V) → Bool) : ∀ {u v : Fin V} (p : (graphOf x).Walk u v),
    reachB p.length x u v = true := by
  intro u v p
  induction p with
  | nil => simp [reachB]
  | cons h p ih =>
    simp only [SimpleGraph.Walk.length_cons, reachB, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true]
    exact Or.inr ⟨_, List.mem_finRange _, by simpa [adjB] using h, ih⟩

theorem reachB_iff (x : Fin (tri V) → Bool) (u v : Fin V) :
    reachB V x u v = true ↔ (graphOf x).Reachable u v := by
  constructor
  · exact reachB_sound x V u v
  · rintro ⟨p⟩
    classical
    have h1 := reachB_walk x (p.toPath : (graphOf x).Walk u v)
    have h2 := (p.toPath).property.length_lt
    rw [Fintype.card_fin] at h2
    exact reachB_le x u v _ V h2.le h1

def par (l : List Bool) : Bool := l.foldl xor false

theorem par_aux : ∀ (l : List Bool) (a : Bool), l.foldl xor a = xor a (decide (l.count true % 2 = 1)) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    rw [List.foldl_cons, ih]
    cases b
    · simp
    · have h : decide ((l.count true + 1) % 2 = 1) = !decide (l.count true % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one (l.count true) with h | h <;> simp [Nat.add_mod, h]
      rw [List.count_cons_self, h]
      cases a <;> cases decide (l.count true % 2 = 1) <;> rfl

theorem countP_sum {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = (l.map (fun a => if p a = true then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.countP_cons, List.map_cons, List.sum_cons, ih]; omega

open Classical in
theorem count_reach (f : Fin V → Bool) :
    ((List.finRange V).map f).count true = (Finset.univ.filter (fun u => f u = true)).card := by
  rw [List.count, List.countP_map, countP_sum, Finset.card_filter, Fin.sum_univ_def]
  first | rfl | (congr 1; done) | (congr 1; apply List.map_congr_left; intro u _; simp)

noncomputable def evenB (x : Fin (tri V) → Bool) : Bool :=
  (List.finRange V).all (fun v => !(par ((List.finRange V).map (reachB V x v))))

open Classical in
theorem even_eq (x : Fin (tri V) → Bool) : EVEN V x = evenB x := by
  unfold EVEN evenB
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
  have key : ∀ v : Fin V, (!(par ((List.finRange V).map (reachB V x v)))) = true ↔
      Even (Finset.univ.filter (fun u => (graphOf x).Reachable v u)).card := by
    intro v
    have h1 : (Finset.univ.filter (fun u => (graphOf x).Reachable v u)) =
        Finset.univ.filter (fun u => reachB V x v u = true) := by
      ext u; simp [reachB_iff]
    rw [h1, ← count_reach, par, par_aux, Nat.even_iff]
    simp only [Bool.false_xor, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  constructor
  · intro h v _; exact (key v).2 (h v)
  · intro h v; exact (key v).1 (h v (List.mem_finRange v))

/-! ### EVEN with NOT gates: the circuit -/

theorem Avail.many {B' : Set GateOp} {m : ℕ} (c : ℕ) : ∀ (l : List (CFn m)) (s' : ℕ) (S' : Set (CFn m)),
    Avail B' m s' S' →
    (∀ f ∈ l, ∀ s'' S'', S' ⊆ S'' → Avail B' m s'' S'' → Avail B' m (s'' + c) (insert f S'')) →
    Avail B' m (s' + l.length * c) (S' ∪ {f | f ∈ l}) := by
  intro l
  induction l with
  | nil =>
    intro s' S' h _
    refine h.weaken (by simp) ?_
    rintro f (hf | hf)
    · exact hf
    · simp at hf
  | cons f l ih =>
    intro s' S' h hstep
    have h1 := hstep f (by simp) s' S' subset_rfl h
    have h2 := ih (s' + c) (insert f S') h1 (fun g hg s'' S'' hS'' hav =>
      hstep g (List.mem_cons_of_mem _ hg) s'' S'' ((Set.subset_insert _ _).trans hS'') hav)
    refine h2.weaken (by rw [List.length_cons, Nat.add_mul, one_mul]; omega) ?_
    rintro g (hg | hg)
    · exact Or.inl (Set.mem_insert_of_mem _ hg)
    · rcases List.mem_cons.1 hg with hg | hg
      · exact Or.inl (by rw [hg]; exact Set.mem_insert _ _)
      · exact Or.inr hg

abbrev B3 : Set GateOp := {GateOp.and, GateOp.or, GateOp.not}

theorem Avail.xorGate {m s' : ℕ} {S' : Set (CFn m)} (h : Avail B3 m s' S') {f g : CFn m} (hf : f ∈ S')
    (hg : g ∈ S') : Avail B3 m (s' + 5) (insert (fun x => Bool.xor (f x) (g x)) S') := by
  have h1 := h.not (by simp) hg
  have h2 := h1.and (by simp) (Set.mem_insert_of_mem _ hf) (Set.mem_insert _ _)
  have h3 := h2.not (by simp) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf))
  have h4 := h3.and (by simp) (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)))
  have h5 := h4.or (by simp) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (Set.mem_insert _ _)
  refine h5.weaken (by omega) ?_
  rw [Set.insert_subset_iff]
  constructor
  · have e : (fun x => Bool.xor (f x) (g x)) = fun x => (f x && !g x) || (!f x && g x) := by
      funext x; cases f x <;> cases g x <;> rfl
    rw [e]; exact Set.mem_insert _ _
  · intro y hy
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))))

theorem Avail.xorFold {m : ℕ} : ∀ (l : List (CFn m)) (s' : ℕ) (S' : Set (CFn m)) (f : CFn m),
    Avail B3 m s' S' → f ∈ S' → (∀ g ∈ l, g ∈ S') →
    Avail B3 m (s' + 5 * l.length) (insert (fun x => l.foldl (fun acc g => Bool.xor acc (g x)) (f x)) S') := by
  intro l
  induction l with
  | nil =>
    intro s' S' f h hf _
    exact h.weaken (by simp) (Set.insert_subset hf subset_rfl)
  | cons g l ih =>
    intro s' S' f h hf hl
    have h1 := h.xorGate hf (hl g (by simp))
    have h2 := ih (s' + 5) _ (fun x => Bool.xor (f x) (g x)) h1 (Set.mem_insert _ _)
      (fun g' hg' => Set.mem_insert_of_mem _ (hl g' (by simp [hg'])))
    refine h2.weaken (by rw [List.length_cons]; omega) ?_
    exact Set.insert_subset_iff.mpr ⟨Set.mem_insert _ _,
      fun y hy => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy)⟩

/-- **EVEN has circuits of polynomial size with NOT gates**: about `2 V^4` gates on `V` vertices. -/
theorem even_small (V : ℕ) : PEqualNP.MetaComplexity.HasCircuitSize (tri V) (EVEN V)
    (2 + V * (V * V * (2 * V)) + V * (5 * V + 1) + V) := by
  classical
  obtain ⟨S0, hS0⟩ : ∃ S0 : Set (CFn (tri V)), S0 = insert (fun _ => false)
      (insert (fun _ => true) {f | ∃ i : Fin (tri V), f = fun x => x i}) := ⟨_, rfl⟩
  have h0 : Avail B3 (tri V) 2 S0 := by
    rw [hS0]; exact ((Avail.inputs B3 (tri V)).true (by simp)).false (by simp)
  have hT : (fun _ => true : CFn (tri V)) ∈ S0 := by
    rw [hS0]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hF : (fun _ => false : CFn (tri V)) ∈ S0 := by
    rw [hS0]; exact Set.mem_insert _ _
  have hadj : ∀ u w : Fin V, (fun x => adjB x u w : CFn (tri V)) ∈ S0 := by
    have key : ∀ a b : Fin V, a < b → (fun x => adjB x a b : CFn (tri V)) ∈ S0 := by
      intro a b hab
      have e : (fun x => adjB x a b : CFn (tri V)) =
          fun x => x ⟨tri b.val + a.val, row_lt hab b.isLt⟩ := by
        funext x
        simp only [adjB, adj_of_lt x hab, Bool.decide_eq_true]
      rw [e, hS0]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨_, rfl⟩)
    intro u w
    rcases lt_trichotomy u w with h | h | h
    · exact key u w h
    · have e : (fun x => adjB x u w : CFn (tri V)) = fun _ => false := by
        funext x; simp [adjB, h]
      rw [e]; exact hF
    · have e : (fun x => adjB x u w : CFn (tri V)) = fun x => adjB x w u := by
        funext x
        simp only [adjB, (graphOf x).adj_comm u w]
      rw [e]; exact key w u h
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (CFn (tri V)),
      A = fun t => S0 ∪ {f | ∃ u v : Fin V, f = fun x => reachB t x u v} := ⟨_, rfl⟩
  have hAmem : ∀ t (u v : Fin V), (fun x => reachB t x u v : CFn (tri V)) ∈ A t := by
    intro t u v; rw [hA]; exact Or.inr ⟨u, v, rfl⟩
  have hAS : ∀ t, S0 ⊆ A t := by
    intro t f hf; rw [hA]; exact Or.inl hf
  have hA0 : Avail B3 (tri V) 2 (A 0) := by
    refine h0.weaken le_rfl ?_
    rw [hA]
    rintro f (hf | ⟨u, v, rfl⟩)
    · exact hf
    · by_cases huv : u = v
      · have e : (fun x : Fin (tri V) → Bool => reachB 0 x u v) = fun _ => true := by
          funext x; simp [reachB, huv]
        rw [e]; exact hT
      · have e : (fun x : Fin (tri V) → Bool => reachB 0 x u v) = fun _ => false := by
          funext x; simp [reachB, huv]
        rw [e]; exact hF
  have step : ∀ t < V, ∀ s', Avail B3 (tri V) s' (A t) →
      Avail B3 (tri V) (s' + V * V * (2 * V)) (A (t + 1)) := by
    intro t _ s' hs'
    obtain ⟨targets, htg⟩ : ∃ targets : List (CFn (tri V)), targets =
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_9
        (List.finRange V ×ˢ List.finRange V).map
          (fun p => (fun x => reachB (t + 1) x p.1 p.2 : CFn (tri V))) := ⟨_, rfl⟩
    have hmany := Avail.many (2 * V) targets s' (A t) hs' (by
      intro f hf s'' S'' hS'' hav
      rw [htg] at hf
      obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.1 hf
      obtain ⟨ands, hands⟩ : ∃ ands : List (CFn (tri V)), ands =
          (List.finRange V).map (fun w => (fun x => adjB x u w && reachB t x w v : CFn (tri V))) :=
        ⟨_, rfl⟩
      have hlen : ands.length = V := by rw [hands, List.length_map, List.length_finRange]
      have h1 := Avail.many 1 ands s'' S'' hav (by
        intro g hg s3 S3 hS3 hav3
        rw [hands] at hg
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hg
        exact hav3.and (by simp) (hS3 (hS'' (hAS t (hadj u w)))) (hS3 (hS'' (hAmem t w v))))
      have h2 := h1.orList (by simp) ands (fun x => reachB t x u v) (Or.inl (hS'' (hAmem t u v)))
        (fun g hg => Or.inr hg)
      refine h2.weaken (by rw [hlen]; omega) ?_
      rw [Set.insert_subset_iff]
      constructor
      · have e : (fun x : Fin (tri V) → Bool => reachB (t + 1) x u v) =
            fun x => reachB t x u v || ands.any fun g => g x := by
          funext x
          rw [hands]
          simp [reachB, List.any_map, Function.comp_def]
        show (fun x : Fin (tri V) → Bool => reachB (t + 1) x u v) ∈ _
        rw [e]; exact Set.mem_insert _ _
      · intro y hy
        exact Set.mem_insert_of_mem _ (Or.inl hy))
    have hlen : targets.length = V * V := by
      rw [htg, List.length_map, List.length_product, List.length_finRange]
    refine hmany.weaken (by rw [hlen]) ?_
    intro f hf
    rw [hA] at hf
    rcases hf with hf | ⟨u, v, rfl⟩
    · exact Or.inl (hAS t hf)
    · refine Or.inr ?_
      rw [htg]
      exact List.mem_map.2 ⟨(u, v), List.mem_product.2 ⟨List.mem_finRange u, List.mem_finRange v⟩, rfl⟩
  have hAV := Avail.iterate A (V * V * (2 * V)) V hA0 step
  obtain ⟨tg2, htg2⟩ : ∃ tg2 : List (CFn (tri V)), tg2 = (List.finRange V).map
      (fun v => (fun x => !(par ((List.finRange V).map (reachB V x v))) : CFn (tri V))) := ⟨_, rfl⟩
  have hlen2 : tg2.length = V := by rw [htg2, List.length_map, List.length_finRange]
  have hP := Avail.many (5 * V + 1) tg2 _ (A V) hAV (by
    intro f hf s'' S'' hS'' hav
    rw [htg2] at hf
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hf
    obtain ⟨l, hl⟩ : ∃ l : List (CFn (tri V)), l =
        (List.finRange V).map (fun u => (fun x => reachB V x v u : CFn (tri V))) := ⟨_, rfl⟩
    have hll : l.length = V := by rw [hl, List.length_map, List.length_finRange]
    have h1 := Avail.xorFold l s'' S'' (fun _ => false) hav (hS'' (hAS V hF)) (by
      intro g hg
      rw [hl] at hg
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hg
      exact hS'' (hAmem V v u))
    have h2 := h1.not (by simp) (Set.mem_insert _ _)
    refine h2.weaken (by rw [hll]; omega) ?_
    rw [Set.insert_subset_iff]
    constructor
    · have e : (fun x : Fin (tri V) → Bool => !(par ((List.finRange V).map (reachB V x v)))) =
          fun x => !(l.foldl (fun acc g => Bool.xor acc (g x)) false) := by
        funext x
        rw [hl, par, List.foldl_map, List.foldl_map]
      show (fun x : Fin (tri V) → Bool => !(par ((List.finRange V).map (reachB V x v)))) ∈ _
      rw [e]; exact Set.mem_insert _ _
    · intro y hy
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))
  have h3 := hP.andList (by simp) tg2 (fun _ => true) (Or.inl (hAS V hT)) (fun g hg => Or.inr hg)
  have e : EVEN V = fun x => (fun _ => true : CFn (tri V)) x && tg2.all fun g => g x := by
    funext x
    rw [even_eq, htg2]
    simp [evenB, List.all_map, Function.comp_def]
  rw [hlen2] at h3
  rw [e]
  exact h3.hasCircuitSize (Set.mem_insert _ _)

/-- **NOT gates matter.** EVEN (every connected component of the graph has an even number of vertices) is
monotone, has circuits of polynomial size with AND, OR and NOT gates, and needs more than `n^k` AND/OR gates
on `2 n` vertices, for every `k` and all large `n`. -/
theorem not_gates_matter :
    (∀ (V : ℕ) (x y : Fin (tri V) → Bool), (∀ k, x k = true → y k = true) →
      EVEN V x = true → EVEN V y = true) ∧
    (∀ V : ℕ, PEqualNP.MetaComplexity.HasCircuitSize (tri V) (EVEN V) (2 * V ^ 4 + 5 * V ^ 2 + 2 * V + 2)) ∧
    (∀ k : ℕ, ∃ n0, ∀ n, n0 ≤ n → ∀ D : Circuit, Mono2 D →
      (∀ x : Fin (tri (2 * n)) → Bool, D.eval (List.ofFn x) = EVEN (2 * n) x) → n ^ k < D.size) := by
  refine ⟨fun V x y h hx => even_mono h hx, ?_, even_hard⟩
  intro V
  have e : 2 * V ^ 4 + 5 * V ^ 2 + 2 * V + 2 = 2 + V * (V * V * (2 * V)) + V * (5 * V + 1) + V := by ring
  rw [e]
  exact even_small V



/-! ### Pasted from merged files: Outside/L_clb_241.lean lines 8-224 (one NOT gate removed: `split`) and
Outside/L_clb_470.lean lines 304-423 (`restrictCircuit`), with `Monotone2` replaced by the local `Mono2` -/

open PEqualNP.MetaComplexity

private theorem wm__gh_jkivilin_38a0d021_9 : True := trivial

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h

def MonoGate (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

def LeW (w1 w2 : List Bool) : Prop := ∀ i, w1.getD i false = true → w2.getD i false = true

theorem eval_mono (g : Gate) (hg : MonoGate g) (w1 w2 : List Bool) (h : LeW w1 w2) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map]
    rintro H b ⟨i, hi, rfl⟩
    have := H _ ⟨i, hi, rfl⟩
    simpa using h i (by simpa using this)
  · simp only [List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hb)⟩

theorem foldl_mono : ∀ (gs : List Gate), (∀ g ∈ gs, MonoGate g) → ∀ (w1 w2 : List Bool),
    w1.length = w2.length → LeW w1 w2 → LeW (gs.foldl stp w1) (gs.foldl stp w2)
  | [], _, w1, w2, _, h => h
  | g :: gs, hm, w1, w2, hl, h => by
    simp only [List.foldl_cons]
    apply foldl_mono gs (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    rcases lt_trichotomy i w1.length with h1 | h1 | h1
    · rw [getD_snoc_lt _ _ _ h1] at hi; rw [getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i hi
    · subst h1; rw [getD_snoc_eq] at hi; rw [hl, getD_snoc_eq]
      exact eval_mono g (hm g (List.mem_cons_self ..)) w1 w2 h hi
    · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem leW_ofFn (n : ℕ) (x y : Fin n → Bool) (h : ∀ i : Fin n, x i = true → y i = true) :
    LeW (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · simp [List.getD_eq_getElem?_getD, hin] at hi ⊢
    exact h ⟨i, hin⟩ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem foldl_replace (pre post : List Gate) (g g' : Gate) (w : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => (pre.foldl stp w).getD i false) =
      g.op.eval (g.inputs.map fun i => (pre.foldl stp w).getD i false)) :
    (pre ++ g' :: post).foldl stp w = (pre ++ g :: post).foldl stp w := by
  simp only [List.foldl_append, List.foldl_cons, stp, h]

theorem exists_first {α : Type*} (p : α → Prop) [DecidablePred p] : ∀ (l : List α), (∃ a ∈ l, p a) →
    ∃ pre a post, l = pre ++ a :: post ∧ p a ∧ ∀ b ∈ pre, ¬ p b
  | [], ⟨a, ha, _⟩ => by simp at ha
  | c :: l, ⟨a, ha, hpa⟩ => by
    by_cases hc : p c
    · exact ⟨[], c, l, rfl, hc, by simp⟩
    · have : ∃ a ∈ l, p a := by
        rcases List.mem_cons.1 ha with rfl | h
        · exact absurd hpa hc
        · exact ⟨a, h, hpa⟩
      obtain ⟨pre, b, post, rfl, hb, hpre⟩ := exists_first p l this
      refine ⟨c :: pre, b, post, rfl, hb, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | h
      · exact hc
      · exact hpre d h

def notCount (C : Circuit) : ℕ := (C.gates.filter (fun g => g.op.eval [true] = false)).length

def LeF {n : ℕ} (x y : Fin n → Bool) : Prop := ∀ i : Fin n, x i = true → y i = true

theorem not_val (g : Gate) (hg : g.op = GateOp.not) (W : List Bool) :
    g.op.eval (g.inputs.map fun i => W.getD i false) = !(W.getD (g.inputs.headD W.length) false) := by
  rw [hg]; simp only [GateOp.eval]
  cases g.inputs with
  | nil => simp
  | cons i l => simp

theorem split (n : ℕ) (C : Circuit) (hC : FanInTwo C) (hc : 0 < notCount C) :
    ∃ (Bv : (Fin n → Bool) → Bool) (C0 D : Circuit),
      (∀ x y : Fin n → Bool, LeF x y → Bv x = true → Bv y = true) ∧
      FanInTwo C0 ∧ C0.size = C.size ∧ notCount C0 + 1 = notCount C ∧
      (∀ x, Bv x = true → C0.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      FanInTwo D ∧ D.size = C.size + 1 ∧ notCount D + 1 = notCount C ∧
      (∀ x, Bv x = false → D.eval (List.ofFn x) = C.eval (List.ofFn x)) ∧
      (∀ x, Bv x = true → D.eval (List.ofFn x) = true) := by
  classical
  have hex : ∃ g ∈ C.gates, g.op = GateOp.not := by
    unfold notCount at hc
    obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hc
    rw [List.mem_filter] at hg
    refine ⟨g, hg.1, ?_⟩
    rcases hC g hg.1 with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h | h <;> simp [h, GateOp.eval] at hg ⊢
  obtain ⟨pre, g, post, hgs, hgn, hpre⟩ := exists_first (fun g : Gate => g.op = GateOp.not) _ hex
  have hpreM : ∀ b ∈ pre, MonoGate b := by
    intro b hb
    rcases hC b (by rw [hgs]; simp [hb]) with ⟨hop, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have := hpre b hb
    unfold MonoGate; tauto
  let m := n + pre.length
  let k := g.inputs.headD m
  let W : (Fin n → Bool) → List Bool := fun x => pre.foldl stp (List.ofFn x)
  have hWl : ∀ x, (W x).length = m := by intro x; simp [W, m, len_foldl]
  let Bv : (Fin n → Bool) → Bool := fun x => (W x).getD k false
  let g0 : Gate := ⟨GateOp.or, []⟩
  let g1 : Gate := ⟨GateOp.and, []⟩
  let C0 : Circuit := ⟨pre ++ g0 :: post, C.output⟩
  let C1 : Circuit := ⟨pre ++ g1 :: post, C.output⟩
  let gor : Gate := ⟨GateOp.or, (if k < m then [k] else []) ++ [C.output]⟩
  let D : Circuit := ⟨C1.gates ++ [gor], n + C.size⟩
  have hnv : ∀ x, g.op.eval (g.inputs.map fun i => (W x).getD i false) = !(Bv x) := by
    intro x; rw [not_val g hgn, hWl]
  have hcount : notCount C = notCount C0 + 1 := by
    simp [notCount, C0, g0, hgs, List.filter_append, List.filter_cons, hgn, GateOp.eval]; omega
  have hcount1 : notCount D = notCount C0 := by
    simp [notCount, C0, g0, D, C1, g1, gor, List.filter_append, List.filter_cons, GateOp.eval]
  have hC0w : ∀ x, Bv x = true → C0.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g0, GateOp.eval]
  have hC1w : ∀ x, Bv x = false → C1.wires (List.ofFn x) = C.wires (List.ofFn x) := by
    intro x hx
    rw [wires_eq, wires_eq, hgs]
    apply foldl_replace
    rw [hnv x, hx]; simp [g1, GateOp.eval]
  have hC1l : ∀ x : Fin n → Bool, (C1.wires (List.ofFn x)).length = n + C.size := by
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_10
    intro x; rw [wires_eq, len_foldl]; simp [C1, Circuit.size, hgs]
  have hDe : ∀ x : Fin n → Bool, D.eval (List.ofFn x) = (Bv x || C1.eval (List.ofFn x)) := by
    intro x
    have hpref : k < m → (C1.wires (List.ofFn x)).getD k false = Bv x := by
      intro hk
      rw [wires_eq]
      simp only [C1, List.foldl_append]
      exact getD_foldl_lt _ _ _ (by rw [hWl]; exact hk)
    have hB : ¬ k < m → Bv x = false := fun hk => getD_ge _ _ (by rw [hWl]; omega)
    unfold Circuit.eval
    rw [wires_eq]
    simp only [D, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← wires_eq]
    have := getD_snoc_eq (C1.wires (List.ofFn x))
      (gor.op.eval (gor.inputs.map fun i => (C1.wires (List.ofFn x)).getD i false))
    rw [hC1l] at this
    simp only [stp]
    rw [this]
    simp only [gor, GateOp.eval]
    by_cases hk : k < m
    · simp only [hk, ite_true, List.singleton_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hpref hk]
    · simp only [hk, ite_false, List.nil_append, List.map_cons, List.map_nil, List.any_cons,
        List.any_nil, id, Bool.or_false]
      rw [hB hk]; rfl
  refine ⟨Bv, C0, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hx
    exact foldl_mono pre hpreM _ _ (by simp) (leW_ofFn n x y hxy) k hx
  · intro b hb
    simp only [C0, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | rfl | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g0]
    · exact hC b (by rw [hgs]; simp [hb])
  · simp [C0, Circuit.size, hgs]
  · omega
  · intro x hx; unfold Circuit.eval; rw [hC0w x hx]
  · intro b hb
    simp only [D, C1, List.mem_append, List.mem_cons, List.mem_singleton] at hb
    rcases hb with (hb | rfl | hb) | hb
    · exact hC b (by rw [hgs]; simp [hb])
    · simp [g1]
    · exact hC b (by rw [hgs]; simp [hb])
    · simp at hb; subst hb
      refine ⟨by simp [gor], ?_⟩
      simp only [gor, List.length_append]; split_ifs <;> simp
  · simp [D, C1, Circuit.size, hgs]; omega
  · omega
  · intro x hx; rw [hDe, hx]; unfold Circuit.eval; rw [hC1w x hx]; rfl
  · intro x hx; rw [hDe, hx]; rfl

private theorem wm__gh_jkivilin_38a0d021_10 : True := trivial

theorem mono2_of (C : Circuit) (hC : FanInTwo C) (h0 : notCount C = 0) : Mono2 C := by
  intro g hg
  refine ⟨?_, (hC g hg).2⟩
  have hop := (hC g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    unfold notCount at h0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
    exact h0 g hg (by simp [h, GateOp.eval])


theorem restrictCircuit {n m : ℕ} (C : Circuit) (hC : Mono2 C)
    (f : Fin n → Sum Bool (Fin m)) :
    ∃ Q : Circuit, Mono2 Q ∧ Q.size ≤ C.size + 2 ∧
      ∀ y : Fin m → Bool,
        Q.eval (List.ofFn y) = C.eval (List.ofFn (fun i => (f i).elim id y)) := by
  let ren (i : ℕ) : ℕ :=
    if h : i < n then
      (f ⟨i, h⟩).elim (fun b => if b then m else m + 1) Fin.val
    else m + 2 + (i - n)
  let gate (g : Gate) : Gate := ⟨g.op, g.inputs.map ren⟩
  let gt : Gate := ⟨GateOp.and, []⟩
  let gf : Gate := ⟨GateOp.or, []⟩
  refine ⟨⟨gt :: gf :: C.gates.map gate, ren C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ gt :: gf :: C.gates.map gate at hg
    simp only [List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨a, ha, rfl⟩
    · simp [gt]
    · simp [gf]
    · simpa [gate] using hC a ha
  · change (gt :: gf :: C.gates.map gate).length ≤ C.gates.length + 2
    simp
  · intro y
    have replay : ∀ (gs : List Gate) (u w : List Bool),
        n ≤ w.length → u.length + n = w.length + (m + 2) →
        (∀ i, u.getD (ren i) false = w.getD i false) →
        ∀ i, ((gs.map gate).foldl stp u).getD (ren i) false =
          (gs.foldl stp w).getD i false := by
      intro gs
      induction gs with
      | nil => intro u w _ _ h i; exact h i
      | cons g gs ih =>
        intro u w hw hlen h i
        let b := g.op.eval (g.inputs.map fun j => w.getD j false)
        have hmap : (gate g).inputs.map (fun j => u.getD j false) =
            g.inputs.map (fun j => w.getD j false) := by
          change (g.inputs.map ren).map (fun j => u.getD j false) = _
          rw [List.map_map]
          exact congrArg (fun k : ℕ → Bool => g.inputs.map k) (funext h)
        have hstep : stp u (gate g) = u ++ [b] := by
          change u ++ [g.op.eval ((gate g).inputs.map fun j => u.getD j false)] = _
          rw [hmap]
        simp only [List.map_cons, List.foldl_cons, hstep]
        change ((gs.map gate).foldl stp (u ++ [b])).getD (ren i) false =
          (gs.foldl stp (w ++ [b])).getD i false
        apply ih (u ++ [b]) (w ++ [b])
        · simp only [List.length_append, List.length_singleton]; omega
        · simp only [List.length_append, List.length_singleton]; omega
        · intro j
          have hren : j < n → ren j < m + 2 := by
            intro hj
            simp only [ren, dif_pos hj]
            cases f ⟨j, hj⟩ with
            | inl a => cases a <;> simp <;> omega
            | inr a => exact Nat.lt_trans a.isLt (by omega)
          have hshift : n ≤ j → ren j + n = m + 2 + j := by
            intro hj
            simp only [ren, dif_neg (Nat.not_lt_of_ge hj)]
            omega
          by_cases hj : j < w.length
          · have hu : ren j < u.length := by
              by_cases hn : j < n
              · have := hren hn
                omega
              · have := hshift (by omega)
                omega
            rw [getD_snoc_lt _ _ _ hu, getD_snoc_lt _ _ _ hj, h]
          · have hs := hshift (by omega)
            by_cases he : j = w.length
            · have hu : ren j = u.length := by omega
              rw [hu, he, getD_snoc_eq, getD_snoc_eq]
            · have hu : (u ++ [b]).length ≤ ren j := by
                simp only [List.length_append, List.length_singleton]; omega
              have hw' : (w ++ [b]).length ≤ j := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [getD_ge _ _ hu, getD_ge _ _ hw']
    have base : ∀ i,
        (((List.ofFn y) ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y)).getD i false := by
      intro i
      let u := List.ofFn y
      let w := List.ofFn (fun j => (f j).elim id y)
      have hu : u.length = m := List.length_ofFn
      have hw : w.length = n := List.length_ofFn
      change ((u ++ [true]) ++ [false]).getD (ren i) false = w.getD i false
      by_cases hi : i < n
      · have hi' : i < w.length := by omega
        rw [List.getD_eq_getElem _ _ hi']
        change ((u ++ [true]) ++ [false]).getD (ren i) false =
          (List.ofFn (fun j => (f j).elim id y))[i]'hi'
        rw [List.getElem_ofFn]
        simp only [ren, dif_pos hi]
        cases hf : f ⟨i, hi⟩ with
        | inl a =>
          cases a with
          | false =>
            change ((u ++ [true]) ++ [false]).getD (m + 1) false = false
            have hl : (u ++ [true]).length = m + 1 := by simp [hu]
            rw [← hl, getD_snoc_eq]
          | true =>
            change ((u ++ [true]) ++ [false]).getD m false = true
            have hl : m < (u ++ [true]).length := by simp [hu]
            rw [getD_snoc_lt _ _ _ hl, ← hu, getD_snoc_eq]
        | inr a =>
          change ((u ++ [true]) ++ [false]).getD a.val false = y a
          have ha : a.val < u.length := by rw [hu]; exact a.isLt
          have ha' : a.val < (u ++ [true]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [getD_snoc_lt _ _ _ ha', getD_snoc_lt _ _ _ ha, List.getD_eq_getElem _ _ ha]
          change (List.ofFn y)[a.val]'ha = y a
          rw [List.getElem_ofFn]
      · simp only [ren, dif_neg hi]
        rw [getD_ge w i (by omega), getD_ge _ _ (by simp [hu] <;> omega)]
    change (((gt :: gf :: C.gates.map gate).foldl stp (List.ofFn y))).getD
      (ren C.output) false =
      (C.gates.foldl stp (List.ofFn (fun i => (f i).elim id y))).getD C.output false
    change ((C.gates.map gate).foldl stp ((List.ofFn y ++ [true]) ++ [false])).getD
      (ren C.output) false = _
    exact replay C.gates _ _ (by simp) (by simp <;> omega) base C.output



/-! ### Blocks: with `T` NOT gates and `2^T` blocks, one block is decided without NOT gates -/

/-- `B` blocks of `m` bits side by side. -/
def blocksIn {m B : ℕ} (z : Fin B → Fin m → Bool) : Fin (B * m) → Bool :=
  fun i => z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Off the set `S` of blocks the input is `ρ`. If all blocks of `S` are negative tests the circuit says no;
if all are tests and one is positive it says yes. -/
def SepB {m B : ℕ} (Neg Pos : (Fin m → Bool) → Prop) (C : Circuit) (S : Finset (Fin B))
    (ρ : Fin B → Fin m → Bool) : Prop :=
  (∀ z : Fin B → Fin m → Bool, (∀ b, b ∉ S → z b = ρ b) → (∀ b ∈ S, Neg (z b)) →
    C.eval (List.ofFn (blocksIn z)) = false) ∧
  (∀ z : Fin B → Fin m → Bool, (∀ b, b ∉ S → z b = ρ b) → (∀ b ∈ S, Neg (z b) ∨ Pos (z b)) →
    (∃ b ∈ S, Pos (z b)) → C.eval (List.ofFn (blocksIn z)) = true)

open Classical in
theorem reduce {m B : ℕ} (Neg Pos : (Fin m → Bool) → Prop) (h0 : Neg (fun _ => false)) :
    ∀ (t : ℕ) (C : Circuit) (S : Finset (Fin B)) (ρ : Fin B → Fin m → Bool), FanInTwo C →
      notCount C = t → 2 ^ t ≤ S.card → (∀ b, Neg (ρ b)) → SepB Neg Pos C S ρ →
      ∃ (C' : Circuit) (S' : Finset (Fin B)) (ρ' : Fin B → Fin m → Bool), FanInTwo C' ∧
        notCount C' = 0 ∧ C'.size ≤ C.size + t ∧ S'.Nonempty ∧ (∀ b, Neg (ρ' b)) ∧
        SepB Neg Pos C' S' ρ' := by
  intro t
  induction t with
  | zero =>
    intro C S ρ hC hn hS hρ hsep
    exact ⟨C, S, ρ, hC, hn, le_rfl, Finset.card_pos.1 (by simpa using hS), hρ, hsep⟩
  | succ t ih =>
    intro C S ρ hC hn hS hρ hsep
    obtain ⟨Bv, C0, D, hmono, hC0, hs0, hn0, he0, hD, hsD, hnD, heD, heD'⟩ :=
      split (B * m) C hC (by omega)
    have h2 : 2 ^ t ≤ S.card := by
      have : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq h2
    have hcard : 2 ^ t ≤ (S \ A).card := by
      have := Finset.card_sdiff_add_card_eq_card hA
      rw [pow_succ] at hS
      omega
    by_cases h1 : ∃ z : Fin B → Fin m → Bool, (∀ b, b ∉ S → z b = ρ b) ∧ (∀ b ∈ A, Neg (z b)) ∧
        (∀ b ∈ S \ A, z b = fun _ => false) ∧ Bv (blocksIn z) = true
    · obtain ⟨z, hz1, hz2, hz3, hz4⟩ := h1
      have hzNeg : ∀ b, Neg (z b) := by
        intro b
        by_cases hbS : b ∈ S
        · by_cases hbA : b ∈ A
          · exact hz2 b hbA
          · rw [hz3 b (Finset.mem_sdiff.2 ⟨hbS, hbA⟩)]; exact h0
        · rw [hz1 b hbS]; exact hρ b
      have hle : ∀ z' : Fin B → Fin m → Bool, (∀ b, b ∉ S \ A → z' b = z b) →
          Bv (blocksIn z') = true := by
        intro z' hz'
        refine hmono (blocksIn z) (blocksIn z') ?_ hz4
        intro i hi
        unfold blocksIn at hi ⊢
        by_cases hb : (finProdFinEquiv.symm i).1 ∈ S \ A
        · rw [hz3 _ hb] at hi
          exact absurd hi (by simp)
        · rw [hz' _ hb]; exact hi
      have hsep' : SepB Neg Pos C0 (S \ A) z := by
        constructor
        · intro z' hz' hneg
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_11
          rw [he0 _ (hle z' hz')]
          apply hsep.1 z'
          · intro b hb
            rw [hz' b (fun h => hb (Finset.mem_sdiff.1 h).1), hz1 b hb]
          · intro b hb
            by_cases hbA : b ∈ A
            · rw [hz' b (fun h => (Finset.mem_sdiff.1 h).2 hbA)]; exact hz2 b hbA
            · exact hneg b (Finset.mem_sdiff.2 ⟨hb, hbA⟩)
        · intro z' hz' htest hpos
          rw [he0 _ (hle z' hz')]
          apply hsep.2 z'
          · intro b hb
            rw [hz' b (fun h => hb (Finset.mem_sdiff.1 h).1), hz1 b hb]
          · intro b hb
            by_cases hbA : b ∈ A
            · rw [hz' b (fun h => (Finset.mem_sdiff.1 h).2 hbA)]; exact Or.inl (hz2 b hbA)
            · exact htest b (Finset.mem_sdiff.2 ⟨hb, hbA⟩)
          · obtain ⟨b, hb, hp⟩ := hpos
            exact ⟨b, (Finset.mem_sdiff.1 hb).1, hp⟩
      obtain ⟨C', S', ρ', g1, g2, g3, g4, g5, g6⟩ := ih C0 (S \ A) z hC0 (by omega) hcard hzNeg hsep'
      exact ⟨C', S', ρ', g1, g2, by omega, g4, g5, g6⟩
    · push_neg at h1
      obtain ⟨ρ2, hρ2⟩ : ∃ ρ2 : Fin B → Fin m → Bool,
          ρ2 = fun b => if b ∈ S \ A then (fun _ => false) else ρ b := ⟨_, rfl⟩
      have hρ2Neg : ∀ b, Neg (ρ2 b) := by
        intro b
        rw [hρ2]
        by_cases hb : b ∈ S \ A
        · simp only [if_pos hb]; exact h0
        · simp only [if_neg hb]; exact hρ b
      have hoff : ∀ z' : Fin B → Fin m → Bool, (∀ b, b ∉ A → z' b = ρ2 b) →
          (∀ b, b ∉ S → z' b = ρ b) ∧ (∀ b ∈ S \ A, z' b = fun _ => false) := by
        intro z' hz'
        constructor
        · intro b hb
          rw [hz' b (fun h => hb (hA h)), hρ2]
          simp only [if_neg (fun h => hb (Finset.mem_sdiff.1 h).1)]
        · intro b hb
          rw [hz' b (Finset.mem_sdiff.1 hb).2, hρ2]
          simp only [if_pos hb]
      have hsep' : SepB Neg Pos D A ρ2 := by
        constructor
        · intro z' hz' hneg
          obtain ⟨o1, o2⟩ := hoff z' hz'
          have hb : Bv (blocksIn z') = false := by
            have := h1 z' o1 hneg o2
            simpa using this
          rw [heD _ hb]
          apply hsep.1 z' o1
          intro b hbS
          by_cases hbA : b ∈ A
          · exact hneg b hbA
          · rw [o2 b (Finset.mem_sdiff.2 ⟨hbS, hbA⟩)]; exact h0
        · intro z' hz' htest hpos
          obtain ⟨o1, o2⟩ := hoff z' hz'
          cases hb : Bv (blocksIn z')
          · rw [heD _ hb]
            apply hsep.2 z' o1
            · intro b hbS
              by_cases hbA : b ∈ A
              · exact htest b hbA
              · rw [o2 b (Finset.mem_sdiff.2 ⟨hbS, hbA⟩)]; exact Or.inl h0
            · obtain ⟨b, hbA, hp⟩ := hpos
              exact ⟨b, hA hbA, hp⟩
          · exact heD' _ hb
      obtain ⟨C', S', ρ', g1, g2, g3, g4, g5, g6⟩ :=
        ih D A ρ2 hD (by omega) (by omega) hρ2Neg hsep'
      exact ⟨C', S', ρ', g1, g2, by omega, g4, g5, g6⟩

open Classical in
/-- **Few NOT gates.** A circuit with at most `T` NOT gates on `2^T` blocks (or more) that says yes when
all blocks are tests and one is positive, and no when all are negative, gives an AND/OR circuit for one
block with at most `T + 2` more gates. -/
theorem few_nots {m B T : ℕ} (Neg Pos : (Fin m → Bool) → Prop) (h0 : Neg (fun _ => false))
    (C : Circuit) (hC : FanInTwo C) (hn : notCount C ≤ T) (hB : 2 ^ T ≤ B)
    (hno : ∀ z : Fin B → Fin m → Bool, (∀ b, Neg (z b)) → C.eval (List.ofFn (blocksIn z)) = false)
    (hyes : ∀ z : Fin B → Fin m → Bool, (∀ b, Neg (z b) ∨ Pos (z b)) → (∃ b, Pos (z b)) →
      C.eval (List.ofFn (blocksIn z)) = true) :
    ∃ Q : Circuit, Mono2 Q ∧ Q.size ≤ C.size + T + 2 ∧ (∀ y, Pos y → Q.eval (List.ofFn y) = true) ∧
      (∀ y, Neg y → Q.eval (List.ofFn y) = false) := by
  have hcard : 2 ^ notCount C ≤ (Finset.univ : Finset (Fin B)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by norm_num) hn).trans hB
  have hsep : SepB Neg Pos C Finset.univ (fun _ _ => false) :=
    ⟨fun z _ hz => hno z (fun b => hz b (Finset.mem_univ b)),
      fun z _ hz hp => hyes z (fun b => hz b (Finset.mem_univ b))
        (by obtain ⟨b, -, hb⟩ := hp; exact ⟨b, hb⟩)⟩
  obtain ⟨C', S', ρ', g1, g2, g3, ⟨b0, hb0⟩, g5, g6⟩ :=
    reduce Neg Pos h0 (notCount C) C Finset.univ (fun _ _ => false) hC rfl hcard (fun _ => h0) hsep
  obtain ⟨zy, hzy⟩ : ∃ zy : (Fin m → Bool) → Fin B → Fin m → Bool,
      zy = fun y b => if b = b0 then y else if b ∈ S' then (fun _ => false) else ρ' b := ⟨_, rfl⟩
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := restrictCircuit (n := B * m) (m := m) C' (mono2_of C' g1 g2)
    (fun i => if (finProdFinEquiv.symm i).1 = b0 then Sum.inr (finProdFinEquiv.symm i).2
      else Sum.inl (if (finProdFinEquiv.symm i).1 ∈ S' then false
        else ρ' (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))
  have hQ : ∀ y : Fin m → Bool, Q.eval (List.ofFn y) = C'.eval (List.ofFn (blocksIn (zy y))) := by
    intro y
    rw [hQ3]
    congr 2
    funext i
    rw [hzy]
    unfold blocksIn
    generalize finProdFinEquiv.symm i = p
    by_cases h1 : p.1 = b0
    · simp [h1]
    · by_cases h2 : p.1 ∈ S' <;> simp [h1, h2]
  have hoff : ∀ y b, b ∉ S' → zy y b = ρ' b := by
    intro y b hb
    rw [hzy]
    have : b ≠ b0 := fun h => hb (h ▸ hb0)
    simp [this, hb]
  have hon : ∀ y b, b ∈ S' → b ≠ b0 → zy y b = fun _ => false := by
    intro y b hb hne
    rw [hzy]; simp [hne, hb]
  have hat : ∀ y, zy y b0 = y := by
    intro y; rw [hzy]; simp
  refine ⟨Q, hQ1, by omega, ?_, ?_⟩
  · intro y hy
    rw [hQ]
    apply g6.2 (zy y) (hoff y)
    · intro b hb
      by_cases hbb : b = b0
      · rw [hbb, hat]; exact Or.inr hy
      · rw [hon y b hb hbb]; exact Or.inl h0
    · exact ⟨b0, hb0, by rw [hat]; exact hy⟩
  · intro y hy
    rw [hQ]
    apply g6.1 (zy y) (hoff y)
    intro b hb
    by_cases hbb : b = b0
    · rw [hbb, hat]; exact hy
    · rw [hon y b hb hbb]; exact h0


/-! ### The upper bound: EVEN of a block inside a larger input, and the OR over the blocks -/

/-- The proof of `even_small`, with the graph read from the input through `g`. -/
theorem even_avail (V N : ℕ) (g : (Fin N → Bool) → (Fin (tri V) → Bool))
    (hg : ∀ k : Fin (tri V), ∃ i : Fin N, ∀ x, g x k = x i) {s0 : ℕ} {S0 : Set (CFn N)}
    (h0 : Avail B3 N s0 S0) (hT : (fun _ => true : CFn N) ∈ S0) (hF : (fun _ => false : CFn N) ∈ S0)
    (hin : ∀ i : Fin N, (fun x => x i : CFn N) ∈ S0) :
    Avail B3 N (s0 + V * (V * V * (2 * V)) + V * (5 * V + 1) + V)
      (insert (fun x => EVEN V (g x)) S0) := by
  classical
  have hadj : ∀ u w : Fin V, (fun x => adjB (g x) u w : CFn N) ∈ S0 := by
    have key : ∀ a b : Fin V, a < b → (fun x => adjB (g x) a b : CFn N) ∈ S0 := by
      intro a b hab
      obtain ⟨i, hi⟩ := hg ⟨tri b.val + a.val, row_lt hab b.isLt⟩
      have e : (fun x => adjB (g x) a b : CFn N) =
          fun x => x i := by
        funext x
        simp only [adjB, adj_of_lt (g x) hab, Bool.decide_eq_true, hi]
      rw [e]
      exact hin i
    intro u w
    rcases lt_trichotomy u w with h | h | h
    · exact key u w h
    · have e : (fun x => adjB (g x) u w : CFn N) = fun _ => false := by
        funext x; simp [adjB, h]
      rw [e]; exact hF
    · have e : (fun x => adjB (g x) u w : CFn N) = fun x => adjB (g x) w u := by
        funext x
        simp only [adjB, (graphOf (g x)).adj_comm u w]
      rw [e]; exact key w u h
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (CFn N),
      A = fun t => S0 ∪ {f | ∃ u v : Fin V, f = fun x => reachB t (g x) u v} := ⟨_, rfl⟩
  have hAmem : ∀ t (u v : Fin V), (fun x => reachB t (g x) u v : CFn N) ∈ A t := by
    intro t u v; rw [hA]; exact Or.inr ⟨u, v, rfl⟩
  have hAS : ∀ t, S0 ⊆ A t := by
    intro t f hf; rw [hA]; exact Or.inl hf
  have hA0 : Avail B3 N s0 (A 0) := by
    refine h0.weaken le_rfl ?_
    rw [hA]
    rintro f (hf | ⟨u, v, rfl⟩)
    · exact hf
    · by_cases huv : u = v
      · have e : (fun x : Fin N → Bool => reachB 0 (g x) u v) = fun _ => true := by
          funext x; simp [reachB, huv]
        rw [e]; exact hT
      · have e : (fun x : Fin N → Bool => reachB 0 (g x) u v) = fun _ => false := by
          funext x; simp [reachB, huv]
        rw [e]; exact hF
  have step : ∀ t < V, ∀ s', Avail B3 N s' (A t) →
      Avail B3 N (s' + V * V * (2 * V)) (A (t + 1)) := by
    intro t _ s' hs'
    obtain ⟨targets, htg⟩ : ∃ targets : List (CFn N), targets =
        (List.finRange V ×ˢ List.finRange V).map
          (fun p => (fun x => reachB (t + 1) (g x) p.1 p.2 : CFn N)) := ⟨_, rfl⟩
    have hmany := Avail.many (2 * V) targets s' (A t) hs' (by
      intro f hf s'' S'' hS'' hav
      rw [htg] at hf
      obtain ⟨⟨u, v⟩, -, rfl⟩ := List.mem_map.1 hf
      obtain ⟨ands, hands⟩ : ∃ ands : List (CFn N), ands =
          (List.finRange V).map (fun w => (fun x => adjB (g x) u w && reachB t (g x) w v : CFn N)) :=
        ⟨_, rfl⟩
      have hlen : ands.length = V := by rw [hands, List.length_map, List.length_finRange]
      have h1 := Avail.many 1 ands s'' S'' hav (by
        intro g hg s3 S3 hS3 hav3
        rw [hands] at hg
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hg
        exact hav3.and (by simp) (hS3 (hS'' (hAS t (hadj u w)))) (hS3 (hS'' (hAmem t w v))))
      have h2 := h1.orList (by simp) ands (fun x => reachB t (g x) u v) (Or.inl (hS'' (hAmem t u v)))
        (fun g hg => Or.inr hg)
      refine h2.weaken (by rw [hlen]; omega) ?_
      rw [Set.insert_subset_iff]
      constructor
      · have e : (fun x : Fin N → Bool => reachB (t + 1) (g x) u v) =
            fun x => reachB t (g x) u v || ands.any fun g => g x := by
          funext x
          rw [hands]
          simp [reachB, List.any_map, Function.comp_def]
        show (fun x : Fin N → Bool => reachB (t + 1) (g x) u v) ∈ _
        rw [e]; exact Set.mem_insert _ _
      · intro y hy
        exact Set.mem_insert_of_mem _ (Or.inl hy))
    have hlen : targets.length = V * V := by
      rw [htg, List.length_map, List.length_product, List.length_finRange]
    refine hmany.weaken (by rw [hlen]) ?_
    intro f hf
    rw [hA] at hf
    rcases hf with hf | ⟨u, v, rfl⟩
    · exact Or.inl (hAS t hf)
    · refine Or.inr ?_
      rw [htg]
      exact List.mem_map.2 ⟨(u, v), List.mem_product.2 ⟨List.mem_finRange u, List.mem_finRange v⟩, rfl⟩
  have hAV := Avail.iterate A (V * V * (2 * V)) V hA0 step
  obtain ⟨tg2, htg2⟩ : ∃ tg2 : List (CFn N), tg2 = (List.finRange V).map
      (fun v => (fun x => !(par ((List.finRange V).map (reachB V (g x) v))) : CFn N)) := ⟨_, rfl⟩
  have hlen2 : tg2.length = V := by rw [htg2, List.length_map, List.length_finRange]
  have hP := Avail.many (5 * V + 1) tg2 _ (A V) hAV (by
    intro f hf s'' S'' hS'' hav
    rw [htg2] at hf
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hf
    obtain ⟨l, hl⟩ : ∃ l : List (CFn N), l =
        (List.finRange V).map (fun u => (fun x => reachB V (g x) v u : CFn N)) := ⟨_, rfl⟩
    have hll : l.length = V := by rw [hl, List.length_map, List.length_finRange]
    have h1 := Avail.xorFold l s'' S'' (fun _ => false) hav (hS'' (hAS V hF)) (by
      intro g hg
      rw [hl] at hg
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hg
      exact hS'' (hAmem V v u))
    have h2 := h1.not (by simp) (Set.mem_insert _ _)
    refine h2.weaken (by rw [hll]; omega) ?_
    rw [Set.insert_subset_iff]
    constructor
    · have e : (fun x : Fin N → Bool => !(par ((List.finRange V).map (reachB V (g x) v)))) =
          fun x => !(l.foldl (fun acc g => Bool.xor acc (g x)) false) := by
        funext x
        rw [hl, par, List.foldl_map, List.foldl_map]
      show (fun x : Fin N → Bool => !(par ((List.finRange V).map (reachB V (g x) v)))) ∈ _
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_12
      rw [e]; exact Set.mem_insert _ _
    · intro y hy
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))
  have h3 := hP.andList (by simp) tg2 (fun _ => true) (Or.inl (hAS V hT)) (fun g' hg' => Or.inr hg')
  have e : (fun x : Fin N → Bool => EVEN V (g x)) =
      fun x => (fun _ => true : CFn N) x && tg2.all fun g' => g' x := by
    funext x
    rw [even_eq, htg2]
    simp [evenB, List.all_map, Function.comp_def]
  rw [hlen2] at h3
  refine h3.weaken le_rfl ?_
  rw [Set.insert_subset_iff]
  constructor
  · rw [e]; exact Set.mem_insert _ _
  · intro f hf
    exact Set.mem_insert_of_mem _ (Or.inl (hAS V hf))

/-- Block `b` of the input. -/
def blk (V B : ℕ) (b : Fin B) (x : Fin (B * tri V) → Bool) : Fin (tri V) → Bool :=
  fun k => x (finProdFinEquiv (b, k))

/-- Some block is a graph all of whose components are even. -/
noncomputable def orEven (V B : ℕ) (x : Fin (B * tri V) → Bool) : Bool :=
  (List.finRange B).any (fun b => EVEN V (blk V B b x))

private theorem wm__gh_jkivilin_38a0d021_12 : True := trivial

theorem blk_blocksIn (V B : ℕ) (z : Fin B → Fin (tri V) → Bool) (b : Fin B) :
    blk V B b (blocksIn z) = z b := by
  funext k
  simp [blk, blocksIn]

theorem orEven_mono (V B : ℕ) {x y : Fin (B * tri V) → Bool} (h : ∀ i, x i = true → y i = true)
    (hx : orEven V B x = true) : orEven V B y = true := by
  unfold orEven at hx ⊢
  rw [List.any_eq_true] at hx ⊢
  obtain ⟨b, hb, hE⟩ := hx
  exact ⟨b, hb, even_mono (fun k hk => h _ hk) hE⟩

open Classical in
theorem even_zero (V : ℕ) (hV : 0 < V) : EVEN V (fun _ => false) = false := by
  unfold EVEN
  rw [decide_eq_false_iff_not]
  intro h
  have h1 := h ⟨0, hV⟩
  have hreach : ∀ u : Fin V, (graphOf (fun _ : Fin (tri V) => false)).Reachable ⟨0, hV⟩ u ↔
      u = ⟨0, hV⟩ := by
    intro u
    constructor
    · intro hr
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => rfl
      | tail _ hadj _ =>
        obtain ⟨k, hk, -⟩ := hadj
        simp at hk
    · intro hu; rw [hu]
  have : Finset.univ.filter (fun u => (graphOf (fun _ : Fin (tri V) => false)).Reachable ⟨0, hV⟩ u) =
      {⟨0, hV⟩} := by
    ext u; simp [hreach]
  rw [this] at h1
  simp at h1

theorem orEven_small (V B : ℕ) : PEqualNP.MetaComplexity.HasCircuitSize (B * tri V) (orEven V B)
    (2 + B * (V * (V * V * (2 * V)) + V * (5 * V + 1) + V) + B) := by
  classical
  obtain ⟨S0, hS0⟩ : ∃ S0 : Set (CFn (B * tri V)), S0 = insert (fun _ => false)
      (insert (fun _ => true) {f | ∃ i : Fin (B * tri V), f = fun x => x i}) := ⟨_, rfl⟩
  have h0 : Avail B3 (B * tri V) 2 S0 := by
    rw [hS0]; exact ((Avail.inputs B3 (B * tri V)).true (by simp)).false (by simp)
  have hT : (fun _ => true : CFn (B * tri V)) ∈ S0 := by
    rw [hS0]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hF : (fun _ => false : CFn (B * tri V)) ∈ S0 := by
    rw [hS0]; exact Set.mem_insert _ _
  have hin : ∀ i : Fin (B * tri V), (fun x => x i : CFn (B * tri V)) ∈ S0 := by
    intro i; rw [hS0]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨tg, htg⟩ : ∃ tg : List (CFn (B * tri V)), tg =
      (List.finRange B).map (fun b => (fun x => EVEN V (blk V B b x) : CFn (B * tri V))) := ⟨_, rfl⟩
  have hlen : tg.length = B := by rw [htg, List.length_map, List.length_finRange]
  have hmany := Avail.many (V * (V * V * (2 * V)) + V * (5 * V + 1) + V) tg 2 S0 h0 (by
    intro f hf s'' S'' hS'' hav
    rw [htg] at hf
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hf
    exact (even_avail V (B * tri V) (blk V B b) (fun k => ⟨finProdFinEquiv (b, k), fun x => rfl⟩) hav
      (hS'' hT) (hS'' hF) (fun i => hS'' (hin i))).weaken (by omega) subset_rfl)
  have h3 := hmany.orList (by simp) tg (fun _ => false) (Or.inl hF) (fun g' hg' => Or.inr hg')
  have e : orEven V B = fun x => (fun _ => false : CFn (B * tri V)) x || tg.any fun g' => g' x := by
    funext x
    rw [htg]
    simp [orEven, List.any_map, Function.comp_def]
  rw [hlen] at h3
  rw [e]
  exact h3.hasCircuitSize (Set.mem_insert _ _)


/-! ### The numbers -/

theorem tri_two (n : ℕ) : tri (2 * n) = n * (2 * n - 1) := by
  unfold tri
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- The number of NOT gates that is not enough: `(j - 1) (log2 m + 1)` for blocks of `m` bits. -/
def Tof (j n : ℕ) : ℕ := (j - 1) * (Nat.log 2 (tri (2 * n)) + 1)

set_option maxHeartbeats 1000000 in
/-- **Few NOT gates do not separate.** For every `j ≥ 1` and `k`, and all large `n`: the function (some
one of `2^T` graphs on `2 n` vertices has only even components) on `N = 2^T m` bits is monotone, has
circuits of size `N^10` with NOT gates, and every circuit for it with at most `(1 - 1/j) log2 N` NOT gates
has more than `N^k` gates. -/
theorem few_not_gates (j k : ℕ) (hj : 1 ≤ j) : ∃ n0, ∀ n, n0 ≤ n →
    (∀ x y : Fin (2 ^ Tof j n * tri (2 * n)) → Bool, (∀ i, x i = true → y i = true) →
      orEven (2 * n) (2 ^ Tof j n) x = true → orEven (2 * n) (2 ^ Tof j n) y = true) ∧
    PEqualNP.MetaComplexity.HasCircuitSize (2 ^ Tof j n * tri (2 * n))
      (orEven (2 * n) (2 ^ Tof j n)) ((2 ^ Tof j n * tri (2 * n)) ^ 10) ∧
    ∀ C : Circuit, FanInTwo C →
      notCount C * j ≤ (j - 1) * Nat.log 2 (2 ^ Tof j n * tri (2 * n)) →
      (∀ x, C.eval (List.ofFn x) = orEven (2 * n) (2 ^ Tof j n) x) →
      (2 ^ Tof j n * tri (2 * n)) ^ k < C.size := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨n1, hn1⟩ := floor_poly (2 * (j' + 1) * k + 3)
  refine ⟨max n1 (4 ^ ((j' + 1) * k) + 2 * (j' + 1) + 2), ?_⟩
  intro n hn
  have hnn1 : n1 ≤ n := (le_max_left _ _).trans hn
  have hnbig : 4 ^ ((j' + 1) * k) + 2 * (j' + 1) + 2 ≤ n := (le_max_right _ _).trans hn
  have h4pos : 1 ≤ 4 ^ ((j' + 1) * k) := Nat.one_le_pow _ _ (by norm_num)
  have hn2 : 2 ≤ n := by omega
  have hm := tri_two n
  have hm_lo : n ^ 2 ≤ tri (2 * n) := by
    rw [hm, sq]; exact Nat.mul_le_mul_left _ (by omega)
  have hm_hi : tri (2 * n) ≤ 2 * n ^ 2 := by
    rw [hm, sq]
    calc n * (2 * n - 1) ≤ n * (2 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (n * n) := by ring
  have hm2 : 2 ≤ tri (2 * n) := by nlinarith
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (tri (2 * n)) := ⟨_, rfl⟩
  have hLle : 2 ^ L ≤ tri (2 * n) := by rw [hL]; exact Nat.pow_log_le_self 2 (by omega)
  have hLlt : tri (2 * n) < 2 ^ (L + 1) := by
    rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hLm : L + 1 ≤ tri (2 * n) := by
    have : L < 2 ^ L := Nat.lt_two_pow_self
    omega
  obtain ⟨T, hT⟩ : ∃ T, T = Tof (j' + 1) n := ⟨_, rfl⟩
  have hTv : T = j' * (L + 1) := by rw [hT, hL]; unfold Tof; simp
  rw [← hT]
  have hB1 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have hN2 : 2 ≤ 2 ^ T * tri (2 * n) := by nlinarith
  refine ⟨fun x y h hx => orEven_mono _ _ h hx, ?_, ?_⟩
  · obtain ⟨C, h1, h2, h3⟩ := orEven_small (2 * n) (2 ^ T)
    refine ⟨C, h1, h2.trans ?_, h3⟩
    have hc : 2 * n * (2 * n * (2 * n) * (2 * (2 * n))) + 2 * n * (5 * (2 * n) + 1) + 2 * n ≤
        56 * tri (2 * n) ^ 2 := by
      have e : 2 * n * (2 * n * (2 * n) * (2 * (2 * n))) + 2 * n * (5 * (2 * n) + 1) + 2 * n =
          32 * n ^ 4 + 20 * n ^ 2 + 4 * n := by ring
      have h4 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h5 : n ≤ n ^ 4 := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h6 : n ^ 4 ≤ tri (2 * n) ^ 2 := by
        calc n ^ 4 = (n ^ 2) ^ 2 := by ring
          _ ≤ tri (2 * n) ^ 2 := Nat.pow_le_pow_left hm_lo 2
      rw [e]; omega
    obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq = 2 ^ T := ⟨_, rfl⟩
    obtain ⟨mm, hmm⟩ : ∃ mm, mm = tri (2 * n) := ⟨_, rfl⟩
    rw [← hBq, ← hmm] at hN2 ⊢
    rw [← hmm] at hc
    rw [← hBq] at hB1
    have hmm1 : 1 ≤ mm ^ 2 := Nat.one_le_pow _ _ (by nlinarith)
    have s1 : 2 + Bq * (2 * n * (2 * n * (2 * n) * (2 * (2 * n))) + 2 * n * (5 * (2 * n) + 1) + 2 * n) + Bq
        ≤ 59 * (Bq * mm ^ 2) := by
      have a1 := Nat.mul_le_mul_left Bq hc
      have a2 : 1 ≤ Bq * mm ^ 2 := Nat.mul_pos (by omega) (by omega)
      have a3 : Bq ≤ Bq * mm ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
      have a4 : Bq * (56 * mm ^ 2) = 56 * (Bq * mm ^ 2) := by ring
      omega
    have s2 : 59 * (Bq * mm ^ 2) ≤ (Bq * mm) ^ 10 := by
      have b1 : 2 ^ 8 ≤ (Bq * mm) ^ 8 := Nat.pow_le_pow_left hN2 8
      have b2 : Bq * mm ^ 2 ≤ (Bq * mm) ^ 2 := by
        rw [mul_pow]; exact Nat.mul_le_mul_right _ (by nlinarith)
      calc 59 * (Bq * mm ^ 2) ≤ (Bq * mm) ^ 8 * (Bq * mm) ^ 2 :=
            Nat.mul_le_mul (by omega) b2
        _ = (Bq * mm) ^ 10 := by rw [← pow_add]
    exact s1.trans s2
  · intro C hC hnot hfun
    rw [Nat.add_sub_cancel] at hnot
    have hlogN : Nat.log 2 (2 ^ T * tri (2 * n)) ≤ T + L := by
      have h1 : 2 ^ T * tri (2 * n) < 2 ^ (T + L + 1) := by
        rw [show T + L + 1 = T + (L + 1) by ring, pow_add]
        exact Nat.mul_lt_mul_of_pos_left hLlt (by positivity)
      have := Nat.log_lt_of_lt_pow (by omega) h1
      omega
    have hnc : notCount C ≤ T := by
      have h1 : notCount C * (j' + 1) ≤ j' * (T + L) := hnot.trans (Nat.mul_le_mul_left _ hlogN)
      have h2 : j' * (T + L) ≤ T * (j' + 1) := by
        have : j' * L ≤ T := by rw [hTv]; exact Nat.mul_le_mul_left _ (by omega)
        calc j' * (T + L) = j' * T + j' * L := by ring
          _ ≤ j' * T + T := by omega
          _ = T * (j' + 1) := by ring
      exact Nat.le_of_mul_le_mul_right (h1.trans h2) (by omega)
    obtain ⟨Q, hQ1, hQ2, hQ3, hQ4⟩ := few_nots (m := tri (2 * n)) (B := 2 ^ T) (T := T)
      (fun y => y = (fun _ => false) ∨ ∃ c : Col (2 * n), OddCol c ∧ y = negBits c)
      (fun y => ∃ π ∈ PMs (2 * n), y = posBits π) (Or.inl rfl) C hC hnc le_rfl
      (by
        intro z hz
        rw [hfun]
        by_contra hne
        have ht : orEven (2 * n) (2 ^ T) (blocksIn z) = true := by simpa using hne
        unfold orEven at ht
        rw [List.any_eq_true] at ht
        obtain ⟨b, -, hb⟩ := ht
        rw [blk_blocksIn] at hb
        rcases hz b with h | ⟨c, hc, h⟩
        · rw [h, even_zero _ (by omega)] at hb; exact absurd hb (by simp)
        · rw [h, even_neg c hc] at hb; exact absurd hb (by simp))
      (by
        rintro z - ⟨b, π, hπ, hb⟩
        rw [hfun]
        unfold orEven
        rw [List.any_eq_true]
        refine ⟨b, List.mem_finRange b, ?_⟩
        rw [blk_blocksIn, hb]
        exact even_pos hπ)
    have hfl := hn1 n hnn1 Q hQ1 (fun π hπ => hQ3 _ ⟨π, hπ, rfl⟩)
      (fun c hc => hQ4 _ (Or.inr ⟨c, hc, rfl⟩))
    have hTle : T ≤ 2 * (j' + 1) * n ^ 2 := by
      rw [hTv]
      calc j' * (L + 1) ≤ (j' + 1) * tri (2 * n) := Nat.mul_le_mul (by omega) hLm
        _ ≤ (j' + 1) * (2 * n ^ 2) := Nat.mul_le_mul_left _ hm_hi
        _ = 2 * (j' + 1) * n ^ 2 := by ring
    have hNle : 2 ^ T * tri (2 * n) ≤ 4 ^ (j' + 1) * n ^ (2 * (j' + 1)) := by
      have h1 : 2 ^ T ≤ (2 * tri (2 * n)) ^ j' := by
        rw [hTv, Nat.mul_comm, pow_mul]
        apply Nat.pow_le_pow_left
        rw [pow_succ]; omega
      have h2 : 2 * tri (2 * n) ≤ 4 * n ^ 2 := by omega
      calc 2 ^ T * tri (2 * n) ≤ (2 * tri (2 * n)) ^ j' * (2 * tri (2 * n)) :=
            Nat.mul_le_mul h1 (by omega)
        _ = (2 * tri (2 * n)) ^ (j' + 1) := by rw [pow_succ]
        _ ≤ (4 * n ^ 2) ^ (j' + 1) := Nat.pow_le_pow_left h2 _
        _ = 4 ^ (j' + 1) * n ^ (2 * (j' + 1)) := by rw [mul_pow, ← pow_mul]
    have hNk : (2 ^ T * tri (2 * n)) ^ k ≤ 4 ^ ((j' + 1) * k) * n ^ (2 * (j' + 1) * k) := by
      calc (2 ^ T * tri (2 * n)) ^ k ≤ (4 ^ (j' + 1) * n ^ (2 * (j' + 1))) ^ k :=
            Nat.pow_le_pow_left hNle k
        _ = 4 ^ ((j' + 1) * k) * n ^ (2 * (j' + 1) * k) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    obtain ⟨P, hP⟩ : ∃ P, P = n ^ (2 * (j' + 1) * k) := ⟨_, rfl⟩
    have hP1 : 1 ≤ P := by rw [hP]; exact Nat.one_le_pow _ _ (by omega)
    obtain ⟨c4, hc4⟩ : ∃ c4, c4 = 4 ^ ((j' + 1) * k) := ⟨_, rfl⟩
    rw [← hP, ← hc4] at hNk
    rw [← hc4] at hnbig
    have hn3 : c4 + 2 * (j' + 1) * n ^ 2 + 2 ≤ n ^ 3 := by
      have h1 : (c4 + 2 * (j' + 1) + 2) * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hnbig
      have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h3 : n * n ^ 2 = n ^ 3 := by ring
-- github.com/jkivilin/pequalnp-related-findings · not-gates-matter/lean/NotGates.lean · wm__gh_jkivilin_38a0d021_13
      have h4 : (c4 + 2 * (j' + 1) + 2) * n ^ 2 = c4 * n ^ 2 + 2 * (j' + 1) * n ^ 2 + 2 * n ^ 2 := by ring
      have h5 : c4 ≤ c4 * n ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hK : n ^ (2 * (j' + 1) * k + 3) = P * n ^ 3 := by rw [hP, pow_add]
    have hfin : (2 ^ T * tri (2 * n)) ^ k + T + 2 ≤ n ^ (2 * (j' + 1) * k + 3) := by
      rw [hK]
      calc (2 ^ T * tri (2 * n)) ^ k + T + 2 ≤ c4 * P + 2 * (j' + 1) * n ^ 2 + 2 := by omega
        _ ≤ P * (c4 + 2 * (j' + 1) * n ^ 2 + 2) := by
            have hX : 2 * (j' + 1) * n ^ 2 ≤ P * (2 * (j' + 1) * n ^ 2) :=
              Nat.le_mul_of_pos_left _ (by omega)
            have e : P * (c4 + 2 * (j' + 1) * n ^ 2 + 2) =
                c4 * P + P * (2 * (j' + 1) * n ^ 2) + 2 * P := by ring
            rw [e]; omega
        _ ≤ P * n ^ 3 := Nat.mul_le_mul_left _ hn3
    omega


end NotGates

/-- For every `j ≥ 1` and `k` there are arbitrarily large `N` and a monotone function `F` on `N` inputs that has a
circuit of at most `N ^ 10` gates, while every circuit for `F` in which at most `(1 - 1 / j) log₂ N` gates are NOT
gates has more than `N ^ k` gates. -/
theorem few_nots_summary (j k M : ℕ) (hj : 1 ≤ j) :
    ∃ (N : ℕ) (F : (Fin N → Bool) → Bool), M ≤ N ∧
      (∀ x y : Fin N → Bool, (∀ i, x i = true → y i = true) → F x = true → F y = true) ∧
      PEqualNP.MetaComplexity.HasCircuitSize N F (N ^ 10) ∧
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
        (C.gates.filter (fun g => g.op.eval [true] = false)).length * j ≤ (j - 1) * Nat.log 2 N →
        (∀ x : Fin N → Bool, C.eval (List.ofFn x) = F x) → N ^ k < C.size := by
  obtain ⟨n0, h⟩ := NotGates.few_not_gates j k hj
  obtain ⟨h1, h2, h3⟩ := h (max n0 (M + 1)) (le_max_left _ _)
  refine ⟨_, _, ?_, h1, h2, fun C hC hn hx => h3 C hC hn hx⟩
  have hm : M + 1 ≤ max n0 (M + 1) := le_max_right _ _
  generalize max n0 (M + 1) = n at hm
  have hp : 1 ≤ 2 ^ NotGates.Tof j n := Nat.one_le_two_pow
  have ht : M ≤ NotGates.tri (2 * n) := by
    unfold NotGates.tri
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : M ≤ 2 * n - 1 := by omega
    have h2 : 2 ≤ 2 * n := by omega
    calc M * 2 ≤ (2 * n - 1) * (2 * n) := Nat.mul_le_mul h1 h2
      _ = 2 * n * (2 * n - 1) := Nat.mul_comm _ _
  calc M ≤ NotGates.tri (2 * n) := ht
    _ = 1 * NotGates.tri (2 * n) := (one_mul _).symm
    _ ≤ 2 ^ NotGates.Tof j n * NotGates.tri (2 * n) := Nat.mul_le_mul_right _ hp

#print axioms NotGates.not_gates_matter
#print axioms few_nots_summary

-- End of not-gates-matter/lean/NotGates.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_38a0d021
