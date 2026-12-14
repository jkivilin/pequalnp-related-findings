import Mathlib

/-
  counting-mod-3/lean/Mod3.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_0f76ee98.
-/

/-!
The definitions of circuits over all two-input gates that follow are those of the pequalnp.com project
(github.com/open-goat/pequalnp-proofs, PEqualNP/Defs/BinaryCircuit.lean, Apache 2.0).
-/

namespace PEqualNP.MetaComplexity

/-- A gate over the full binary basis: any function of two Boolean arguments, and the indices
of the two wires it reads. -/
structure BinaryGate where
  /-- The operation: any of the sixteen Boolean functions of two arguments. -/
  op : Bool → Bool → Bool
  /-- The index of the wire read as the left argument. -/
  left : ℕ
  /-- The index of the wire read as the right argument. -/
  right : ℕ

/-- A circuit over the full binary basis: its gates in evaluation order and the index of its
output wire. -/
structure BinaryCircuit where
  /-- The gates. Gate number `j` (from `0`) produces wire `(input length) + j`. -/
  gates : List BinaryGate
  /-- The index of the output wire. -/
  output : ℕ

/-- The values of all wires on input `x`: the bits of `x`, then one value per gate. A wire
that does not exist when a gate is evaluated reads `false`. -/
def BinaryCircuit.wires (C : BinaryCircuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op (w.getD g.left false) (w.getD g.right false)]) x

/-- The value of the circuit on input `x`: the value of its output wire, `false` if there is
none. -/
def BinaryCircuit.eval (C : BinaryCircuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false

/-- The size: the number of gates. -/
def BinaryCircuit.size (C : BinaryCircuit) : ℕ :=
  C.gates.length

/-- The function `f` on `n` inputs has a circuit over the full binary basis with at most `s`
gates. The parallel of `HasCircuitSize`, with every two-input gate allowed. -/
def HasBinarySize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : BinaryCircuit, C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x

end PEqualNP.MetaComplexity

/-!
# Counting mod 3 over all two-input gates

Circuits as lists of nodes: a node is an operation with two source functions and a rank. A source must be
trivial (a constant, an input or its negation) or equal up to negation to a node of smaller rank.
Restricting inputs keeps the list; nodes that became trivial or equal up to negation to a node of smaller
rank are erased one at a time. Nothing is rewired.
-/

namespace Mod3Floor

open PEqualNP.MetaComplexity

abbrev Fn (n : ℕ) := (Fin n → Bool) → Bool

variable {n : ℕ}

/-- Constants, inputs and negated inputs. -/
def Triv (g : Fn n) : Prop := (∃ b, g = fun _ => b) ∨ ∃ i b, g = fun x => xor (x i) b

/-- Equal up to negation. -/
def Twin (g h : Fn n) : Prop := ∃ b, h = fun x => xor (g x) b

theorem Twin.refl (g : Fn n) : Twin g g := ⟨false, by funext x; simp⟩

theorem Twin.trans {g h k : Fn n} (h1 : Twin g h) (h2 : Twin h k) : Twin g k := by
  obtain ⟨b, rfl⟩ := h1
  obtain ⟨b', rfl⟩ := h2
  exact ⟨xor b b', by funext x; simp [Bool.xor_assoc]⟩

theorem Triv.twin {g h : Fn n} (hg : Triv g) (h1 : Twin g h) : Triv h := by
  obtain ⟨b, rfl⟩ := h1
  rcases hg with ⟨c, rfl⟩ | ⟨i, c, rfl⟩
  · exact Or.inl ⟨xor c b, rfl⟩
  · exact Or.inr ⟨i, xor c b, by funext x; simp [Bool.xor_assoc]⟩

theorem bool_fn (φ : Bool → Bool) : (∀ t, φ t = φ false) ∨ (∀ t, φ t = xor t (φ false)) := by
  by_cases h : φ true = φ false
  · left; intro t; cases t <;> simp [h]
  · right; intro t; cases t
    · simp
    · generalize φ true = a at h ⊢
      generalize φ false = b at h ⊢
      cases a <;> cases b <;> simp at h ⊢

theorem Triv.post {w : Fn n} (hw : Triv w) (φ : Bool → Bool) : Triv (fun x => φ (w x)) := by
  rcases bool_fn φ with h | h
  · exact Or.inl ⟨φ false, funext fun x => h _⟩
  · exact hw.twin ⟨φ false, funext fun x => h _⟩

/-- A gate: its operation, its two sources as functions, and a rank. -/
structure Node (n : ℕ) where
  op : Bool → Bool → Bool
  u : Fn n
  w : Fn n
  rk : ℕ

noncomputable instance : DecidableEq (Node n) := Classical.decEq _

def Node.fn (nd : Node n) : Fn n := fun x => nd.op (nd.u x) (nd.w x)

/-- Available below rank `r`: trivial, or equal up to negation to a node of rank below `r`. -/
def Avail (l : List (Node n)) (r : ℕ) (g : Fn n) : Prop :=
  Triv g ∨ ∃ nd ∈ l, nd.rk < r ∧ Twin nd.fn g

def Net (l : List (Node n)) : Prop :=
  (l.map Node.rk).Nodup ∧ ∀ nd ∈ l, Avail l nd.rk nd.u ∧ Avail l nd.rk nd.w

def Computes (l : List (Node n)) (f : Fn n) : Prop := ∃ r, Avail l r f

theorem Avail.mono {l l' : List (Node n)} {r r' : ℕ} {g : Fn n} (h : Avail l r g)
    (hs : ∀ a ∈ l, a ∈ l') (hr : r ≤ r') : Avail l' r' g := by
  rcases h with h | ⟨a, ha, har, hat⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, hs a ha, by omega, hat⟩

theorem Avail.post {l : List (Node n)} {r : ℕ} {w : Fn n} (h : Avail l r w) (φ : Bool → Bool) :
    Avail l r (fun x => φ (w x)) := by
  rcases bool_fn φ with hφ | hφ
  · exact Or.inl (Or.inl ⟨φ false, funext fun x => hφ _⟩)
  · have ht : Twin w (fun x => φ (w x)) := ⟨φ false, funext fun x => hφ _⟩
    rcases h with h | ⟨a, ha, har, hat⟩
    · exact Or.inl (h.twin ht)
    · exact Or.inr ⟨a, ha, har, hat.trans ht⟩

theorem rk_inj {l : List (Node n)} (hl : Net l) {a b : Node n} (ha : a ∈ l) (hb : b ∈ l)
    (h : a.rk = b.rk) : a = b :=
  List.inj_on_of_nodup_map hl.1 ha hb h

/-- Erasing a node that is available below its own rank. -/
theorem prune (l : List (Node n)) (hl : Net l) (nd : Node n) (hnd : nd ∈ l) (hr : Avail l nd.rk nd.fn) :
    Net (l.erase nd) ∧ (∀ r g, Avail l r g → Avail (l.erase nd) r g) ∧
      (l.erase nd).length + 1 = l.length := by
  have key : ∀ r g, Avail l r g → Avail (l.erase nd) r g := by
    rintro r g (h | ⟨a, ha, har, hat⟩)
    · exact Or.inl h
    · by_cases hane : a = nd
      · rw [hane] at har hat
        rcases hr with h | ⟨b, hb, hbr, hbt⟩
        · exact Or.inl (h.twin hat)
        · refine Or.inr ⟨b, ?_, by omega, hbt.trans hat⟩
          refine (List.mem_erase_of_ne ?_).2 hb
          intro hbn
          rw [hbn] at hbr
          omega
      · exact Or.inr ⟨a, (List.mem_erase_of_ne hane).2 ha, har, hat⟩
  refine ⟨⟨?_, ?_⟩, key, ?_⟩
  · exact hl.1.sublist ((List.erase_sublist).map _)
  · intro a ha
    have := hl.2 a (List.mem_of_mem_erase ha)
    exact ⟨key _ _ this.1, key _ _ this.2⟩
  · rw [List.length_erase_of_mem hnd]
    have := List.length_pos_of_mem hnd
    omega

/-! ### Substituting the inputs -/

def Node.pull {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) (nd : Node n) : Node m :=
  ⟨nd.op, fun y => nd.u (σ y), fun y => nd.w (σ y), nd.rk⟩

/-- Every coordinate is a constant or a literal. -/
def LitMap {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) : Prop := ∀ i, Triv (fun y => σ y i)

theorem Triv.pull {m : ℕ} {σ : (Fin m → Bool) → (Fin n → Bool)} (hσ : LitMap σ) {g : Fn n} (hg : Triv g) :
    Triv (fun y => g (σ y)) := by
  rcases hg with ⟨c, rfl⟩ | ⟨i, c, rfl⟩
  · exact Or.inl ⟨c, rfl⟩
  · exact (hσ i).twin ⟨c, rfl⟩

theorem Avail.pull {m : ℕ} {σ : (Fin m → Bool) → (Fin n → Bool)} (hσ : LitMap σ) {l : List (Node n)} {r : ℕ}
    {g : Fn n} (h : Avail l r g) : Avail (l.map (Node.pull σ)) r (fun y => g (σ y)) := by
  rcases h with h | ⟨a, ha, har, c, rfl⟩
  · exact Or.inl (h.pull hσ)
  · exact Or.inr ⟨a.pull σ, List.mem_map.2 ⟨a, ha, rfl⟩, har, c, rfl⟩

theorem Net.pull {m : ℕ} {σ : (Fin m → Bool) → (Fin n → Bool)} (hσ : LitMap σ) {l : List (Node n)}
    (hl : Net l) : Net (l.map (Node.pull σ)) := by
  refine ⟨?_, ?_⟩
  · have : (l.map (Node.pull σ)).map Node.rk = l.map Node.rk := by
      rw [List.map_map]; rfl
    rw [this]; exact hl.1
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨(hl.2 b hb).1.pull hσ, (hl.2 b hb).2.pull hσ⟩

def Lit (i : Fin n) (g : Fn n) : Prop := ∃ b, g = fun x => xor (x i) b

def Reads (nd : Node n) (i : Fin n) : Prop := Lit i nd.u ∨ Lit i nd.w

/-- A node that reads an input which the substitution makes constant can be erased. -/
theorem reads_pull {m : ℕ} {σ : (Fin m → Bool) → (Fin n → Bool)} {l : List (Node n)} (hl : Net l)
    (hσ : LitMap σ) {nd : Node n} (hnd : nd ∈ l) {p : Fin n} (hR : Reads nd p) {c : Bool}
    (hc : ∀ y, σ y p = c) : Avail (l.map (Node.pull σ)) nd.rk (nd.pull σ).fn := by
  rcases hR with ⟨b, hb⟩ | ⟨b, hb⟩
  · have e : (nd.pull σ).fn = fun y => nd.op (xor c b) (nd.w (σ y)) := by
      funext y; simp [Node.fn, Node.pull, hb, hc]
    rw [e]; exact ((hl.2 nd hnd).2.pull hσ).post (nd.op (xor c b))
  · have e : (nd.pull σ).fn = fun y => nd.op (nd.u (σ y)) (xor c b) := by
      funext y; simp [Node.fn, Node.pull, hb, hc]
    rw [e]; exact ((hl.2 nd hnd).1.pull hσ).post (fun t => nd.op t (xor c b))

/-! ### From the project's circuits -/

def run (gs : List BinaryGate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op (w.getD g.left false) (w.getD g.right false)]) x

theorem run_snoc (gs : List BinaryGate) (g : BinaryGate) (x : List Bool) :
    run (gs ++ [g]) x =
      run gs x ++ [g.op ((run gs x).getD g.left false) ((run gs x).getD g.right false)] := by
  simp [run, List.foldl_append]

theorem run_length (gs : List BinaryGate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

theorem getD_snoc (l : List Bool) (v : Bool) (k : ℕ) :
    (l ++ [v]).getD k false = if k < l.length then l.getD k false else if k = l.length then v else false := by
  by_cases h1 : k < l.length
  · rw [if_pos h1, List.getD_append _ _ _ _ h1]
  · rw [if_neg h1]
    by_cases h2 : k = l.length
    · rw [if_pos h2, h2]; simp
    · rw [if_neg h2]
      apply List.getD_eq_default
      simp; omega

def wf (gs : List BinaryGate) (k : ℕ) : Fn n := fun x => (run gs (List.ofFn x)).getD k false

def mkNode (gs : List BinaryGate) (g : BinaryGate) : Node n :=
  ⟨g.op, wf gs g.left, wf gs g.right, gs.length⟩

theorem toNet (gs : List BinaryGate) : ∃ l : List (Node n), Net l ∧ l.length = gs.length ∧
    (∀ nd ∈ l, nd.rk < gs.length) ∧ ∀ k, Avail l gs.length (wf gs k) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨[], ⟨List.nodup_nil, by simp⟩, rfl, by simp, ?_⟩
    intro k
    left
    by_cases hk : k < n
    · refine Or.inr ⟨⟨k, hk⟩, false, ?_⟩
      funext x
-- github.com/jkivilin/pequalnp-related-findings · counting-mod-3/lean/Mod3.lean · wm__gh_jkivilin_0f76ee98_1
      simp [wf, run, List.getD_eq_getElem?_getD, hk]
    · refine Or.inl ⟨false, ?_⟩
      funext x
      simp [wf, run, List.getD_eq_getElem?_getD, hk]
  | append_singleton gs g ih =>
    obtain ⟨l, hnet, hlen, hrk, hav⟩ := ih
    have hsub : ∀ a ∈ l, a ∈ l ++ [mkNode (n := n) gs g] := fun a ha => List.mem_append_left _ ha
    have hlen' : (gs ++ [g]).length = gs.length + 1 := by simp
    refine ⟨l ++ [mkNode gs g], ⟨?_, ?_⟩, by simp [hlen], ?_, ?_⟩
    · show List.Pairwise (· ≠ ·) _
      rw [List.map_append, List.pairwise_append]
      refine ⟨hnet.1, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      have h1 := hrk a' ha'
      have h2 : b = gs.length := by simpa [mkNode] using hb
      omega
    · intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact ⟨(hnet.2 a h).1.mono hsub le_rfl, (hnet.2 a h).2.mono hsub le_rfl⟩
      · have h' : a = mkNode gs g := by simpa using h
        rw [h']
        exact ⟨(hav g.left).mono hsub le_rfl, (hav g.right).mono hsub le_rfl⟩
    · intro a ha
      rw [hlen']
      rcases List.mem_append.1 ha with h | h
      · have := hrk a h; omega
      · have h' : a = mkNode gs g := by simpa using h
        rw [h']; show gs.length < gs.length + 1; omega
    · intro k
      rw [hlen']
      have e : ∀ x, wf (n := n) (gs ++ [g]) k x = if k < n + gs.length then wf gs k x
          else if k = n + gs.length then (mkNode (n := n) gs g).fn x else false := by
        intro x
        simp only [wf, run_snoc, getD_snoc, run_length, List.length_ofFn]
        rfl
      by_cases h1 : k < n + gs.length
      · have : wf (n := n) (gs ++ [g]) k = wf gs k := funext fun x => by rw [e, if_pos h1]
        rw [this]; exact (hav k).mono hsub (Nat.le_succ _)
      · by_cases h2 : k = n + gs.length
        · have : wf (n := n) (gs ++ [g]) k = (mkNode gs g).fn := funext fun x => by
            rw [e, if_neg h1, if_pos h2]
          rw [this]
          exact Or.inr ⟨mkNode gs g, by simp, by show gs.length < gs.length + 1; omega, Twin.refl _⟩
        · refine Or.inl (Or.inl ⟨false, funext fun x => ?_⟩)
          rw [e, if_neg h1, if_neg h2]

private theorem wm__gh_jkivilin_0f76ee98_1 : True := trivial

theorem of_size {f : Fn n} {s : ℕ} (h : HasBinarySize n f s) :
    ∃ l : List (Node n), Net l ∧ Computes l f ∧ l.length ≤ s := by
  obtain ⟨C, hs, hC⟩ := h
  obtain ⟨l, hnet, hlen, -, hav⟩ := toNet (n := n) C.gates
  refine ⟨l, hnet, ⟨C.gates.length, ?_⟩, by rw [hlen]; exact hs⟩
  have : f = wf C.gates C.output := funext fun x => (hC x).symm
  rw [this]; exact hav _

/-! ### Counting -/

def cnt (x : Fin n → Bool) : ℕ := ∑ i, (x i).toNat

def ins (p : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth (α := fun _ => Bool) p c y

theorem ins_same (p : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) : ins p c y p = c := by
  simp [ins]

theorem cnt_ins (p : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) : cnt (ins p c y) = cnt y + c.toNat := by
  unfold cnt ins
  rw [Fin.sum_univ_succAbove _ p]
  simp [add_comm]

theorem litMap_ins (p : Fin (n + 1)) (c : Bool) : LitMap (ins (n := n) p c) := by
  intro k
  rcases Fin.eq_self_or_eq_succAbove p k with rfl | ⟨k', rfl⟩
  · exact Or.inl ⟨c, by funext y; simp [ins]⟩
  · exact Or.inr ⟨k', false, by funext y; simp [ins]⟩

theorem cnt_update {z : Fin n → Bool} {i : Fin n} (hz : z i = false) {a : Bool} :
    cnt (Function.update z i a) = cnt z + a.toNat := by
  unfold cnt
  have : ∀ k, (Function.update z i a k).toNat = (z k).toNat + if k = i then a.toNat else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [hz]
    · simp [hk]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def upd (z : Fin n → Bool) (i j : Fin n) (a b : Bool) : Fin n → Bool :=
  Function.update (Function.update z i a) j b

theorem cnt_upd {z : Fin n → Bool} {i j : Fin n} (hzi : z i = false) (hzj : z j = false) (hij : i ≠ j)
    {a c : Bool} : cnt (upd z i j a c) = cnt z + a.toNat + c.toNat := by
  have h : Function.update z i a j = false := by simp [Function.update_apply, Ne.symm hij, hzj]
  unfold upd
  rw [cnt_update h, cnt_update hzi]

theorem exZ {N : ℕ} (i j : Fin N) (t : ℕ) (ht : t + 2 ≤ N) :
    ∃ z : Fin N → Bool, z i = false ∧ z j = false ∧ cnt z = t := by
  classical
  have hcard : t ≤ ((Finset.univ.erase i).erase j).card := by
    have h1 : (Finset.univ.erase i).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    have h2 := Finset.pred_card_le_card_erase (s := Finset.univ.erase i) (a := j)
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
  have hi : i ∉ T := fun h => by have := hT h; simp at this
  have hj : j ∉ T := fun h => by have := hT h; simp at this
  refine ⟨fun k => decide (k ∈ T), by simp [hi], by simp [hj], ?_⟩
  have h : ∀ k : Fin N, (decide (k ∈ T)).toNat = if k ∈ T then 1 else 0 := by
    intro k; by_cases hk : k ∈ T <;> simp [hk]
  simp only [cnt, h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp [hTc]

/-! ### The class of functions -/

/-- The three subfunctions for `x_i x_j = 00, 01, 11` are pairwise different. -/
def Sep (f : Fn n) (i j : Fin n) : Prop :=
  (∃ z, f (upd z i j false false) ≠ f (upd z i j false true)) ∧
  (∃ z, f (upd z i j false true) ≠ f (upd z i j true true)) ∧
  (∃ z, f (upd z i j false false) ≠ f (upd z i j true true))

/-- The three pairs `v m v (m+1)`, `v (m+1) v (m+2)`, `v (m+2) v (m+3)` are different. -/
def Win (v : ℕ → Bool) (m : ℕ) : Prop :=
  (v m ≠ v (m + 1) ∨ v (m + 1) ≠ v (m + 2)) ∧ (v (m + 1) ≠ v (m + 2) ∨ v (m + 2) ≠ v (m + 3)) ∧
    (v m ≠ v (m + 2) ∨ v (m + 1) ≠ v (m + 3))

def NC (v : ℕ → Bool) : Prop := ¬ (v 0 = v 1 ∧ v 1 = v 2)

def Cls (n : ℕ) (v : ℕ → Bool) : Prop := (n = 2 ∧ NC v) ∨ ∃ m, m + 3 ≤ n ∧ Win v m

theorem sep_of_win {N : ℕ} (v : ℕ → Bool) (m : ℕ) (hm : m + 3 ≤ N) (hw : Win v m) (i j : Fin N)
    (hij : i ≠ j) : Sep (fun x => v (cnt x)) i j := by
  have aux : ∀ t, t + 2 ≤ N → ∀ a c a' c' : Bool,
      v (t + a.toNat + c.toNat) ≠ v (t + a'.toNat + c'.toNat) →
      ∃ z, (fun x => v (cnt x)) (upd z i j a c) ≠ (fun x => v (cnt x)) (upd z i j a' c') := by
    intro t ht a c a' c' h
    obtain ⟨z, hzi, hzj, hc⟩ := exZ i j t ht
    refine ⟨z, ?_⟩
    show v (cnt _) ≠ v (cnt _)
    rw [cnt_upd hzi hzj hij, cnt_upd hzi hzj hij, hc]
    exact h
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · rcases h1 with h | h
    · exact aux m (by omega) false false false true h
    · exact aux (m + 1) (by omega) false false false true h
  · rcases h2 with h | h
    · exact aux m (by omega) false true true true h
    · exact aux (m + 1) (by omega) false true true true h
  · rcases h3 with h | h
    · exact aux m (by omega) false false true true h
    · exact aux (m + 1) (by omega) false false true true h

theorem cls_restrict (n : ℕ) (v : ℕ → Bool) (hn : 2 ≤ n) (h : ∃ m, m + 3 ≤ n + 1 ∧ Win v m) :
    ∃ c : Bool, Cls n (fun t => v (t + c.toNat)) := by
  obtain ⟨m, hm, hw⟩ := h
  by_cases h2 : n = 2
  · have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨false, Or.inl ⟨h2, ?_⟩⟩
    rintro ⟨a, b⟩
    rcases hw.1 with h | h
    · exact h a
    · exact h b
  · by_cases h3 : m + 3 ≤ n
    · exact ⟨false, Or.inr ⟨m, h3, hw⟩⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact ⟨true, Or.inr ⟨m', by omega, hw⟩⟩

theorem sym2_not_triv (v : ℕ → Bool) (hnc : NC v) : ¬ Triv (fun x : Fin 2 → Bool => v (cnt x)) := by
  rintro (⟨b, hb⟩ | ⟨k, b, hb⟩)
  · have h0 := congrFun hb ![false, false]
    have h1 := congrFun hb ![true, false]
    have h2 := congrFun hb ![true, true]
    simp [cnt, Fin.sum_univ_two] at h0 h1 h2
    exact hnc ⟨by rw [h0, h1], by rw [h1, h2]⟩
  · have h1 := congrFun hb ![true, false]
    have h2 := congrFun hb ![false, true]
    simp [cnt, Fin.sum_univ_two] at h1 h2
    fin_cases k <;> simp at h1 h2 <;> (rw [h1] at h2; revert h2; cases b <;> simp)

theorem sep_not_triv (hn : 2 ≤ n) (f : Fn n) (hsep : ∀ i j, i ≠ j → Sep f i j) : ¬ Triv f := by
  rintro (⟨b, rfl⟩ | ⟨k, b, rfl⟩)
  · obtain ⟨⟨z, hz⟩, -, -⟩ := hsep ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    exact hz rfl
  · obtain ⟨j, hj⟩ : ∃ j : Fin n, k ≠ j := by
      by_cases h : k.val = 0
      · exact ⟨⟨1, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h' => by have := congrArg Fin.val h'; simp at this; omega⟩
    obtain ⟨⟨z, hz⟩, -, -⟩ := hsep k j hj
    apply hz
    simp [upd, Function.update_apply, hj]

theorem exists_min (l : List (Node n)) (hl : l ≠ []) : ∃ nd ∈ l, ∀ a ∈ l, nd.rk ≤ a.rk := by
  induction l with
  | nil => exact absurd rfl hl
  | cons b l ih =>
    by_cases h : l = []
    · subst h; exact ⟨b, by simp, by simp⟩
    · obtain ⟨m, hm, hmin⟩ := ih h
      by_cases hbm : b.rk ≤ m.rk
      · refine ⟨b, by simp, ?_⟩
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact le_rfl
        · exact hbm.trans (hmin a ha)
      · refine ⟨m, by simp [hm], ?_⟩
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · omega
        · exact hmin a ha

/-- In a net for a function with three subfunctions for every pair of inputs: some node can be erased, or
the node of least rank reads an input that another node reads too. -/
theorem first_gate (hn : 2 ≤ n) (f : Fn n) (hsep : ∀ i j, i ≠ j → Sep f i j) (l : List (Node n))
    (hl : Net l) (hf : Computes l f) :
    (∃ nd ∈ l, Avail l nd.rk nd.fn) ∨
      ∃ G ∈ l, ∃ nd2 ∈ l, nd2 ≠ G ∧ ∃ p, Reads G p ∧ Reads nd2 p := by
  by_cases hred : ∃ nd ∈ l, Avail l nd.rk nd.fn
  · exact Or.inl hred
  right
  push_neg at hred
  have hnt := sep_not_triv hn f hsep
  obtain ⟨r, hf⟩ := hf
  have hne : l ≠ [] := by
    rintro rfl
    rcases hf with h | ⟨a, ha, -⟩
    · exact hnt h
    · simp at ha
  obtain ⟨G, hG, hmin⟩ := exists_min l hne
  have hsrc : ∀ s, Avail l G.rk s → Triv s := by
    rintro s (h | ⟨a, ha, har, -⟩)
    · exact h
    · have := hmin a ha; omega
  have hGu := hsrc _ (hl.2 G hG).1
  have hGw := hsrc _ (hl.2 G hG).2
  have hGfn : ¬ Triv G.fn := fun h => hred G hG (Or.inl h)
  have hu : ∃ i b, G.u = fun x => xor (x i) b := by
    rcases hGu with ⟨b, hb⟩ | h
    · exfalso; apply hGfn
      have e : G.fn = fun x => G.op b (G.w x) := by funext x; simp [Node.fn, hb]
      rw [e]; exact hGw.post (G.op b)
    · exact h
  have hw : ∃ i b, G.w = fun x => xor (x i) b := by
    rcases hGw with ⟨b, hb⟩ | h
    · exfalso; apply hGfn
      have e : G.fn = fun x => G.op (G.u x) b := by funext x; simp [Node.fn, hb]
      rw [e]; exact hGu.post (fun t => G.op t b)
    · exact h
  obtain ⟨i, b, hb⟩ := hu
-- github.com/jkivilin/pequalnp-related-findings · counting-mod-3/lean/Mod3.lean · wm__gh_jkivilin_0f76ee98_2
  obtain ⟨j, b', hb'⟩ := hw
  have hij : i ≠ j := by
    rintro rfl
    apply hGfn
    have e : G.fn = fun x => G.op (xor (x i) b) (xor (x i) b') := by funext x; simp [Node.fn, hb, hb']
    rw [e]
    exact Triv.post (w := fun x => x i) (Or.inr ⟨i, false, by funext x; simp⟩)
      (fun t => G.op (xor t b) (xor t b'))
  have hRi : Reads G i := Or.inl ⟨b, hb⟩
  have hRj : Reads G j := Or.inr ⟨b', hb'⟩
  refine ⟨G, hG, ?_⟩
  by_contra hno
  push_neg at hno
  have hinv : ∀ r, ∀ nd ∈ l, nd.rk = r → ∀ x x' : Fin n → Bool,
      (∀ k, k ≠ i → k ≠ j → x k = x' k) → G.fn x = G.fn x' → nd.fn x = nd.fn x' := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro nd hnd hr x x' hxx hg
      by_cases hndG : nd = G
      · rw [hndG]; exact hg
      have hs : ∀ s : Fn n, Avail l nd.rk s → (∀ p, Lit p s → p ≠ i ∧ p ≠ j) → s x = s x' := by
        rintro s ((⟨c, rfl⟩ | ⟨k, c, rfl⟩) | ⟨a, ha, har, c, rfl⟩) hlit
        · rfl
        · have := hlit k ⟨c, rfl⟩
          show xor (x k) c = xor (x' k) c
          rw [hxx k this.1 this.2]
        · show xor (a.fn x) c = xor (a.fn x') c
          rw [ih a.rk (by omega) a ha rfl x x' hxx hg]
      have h1 := hs nd.u (hl.2 nd hnd).1 (fun p hp =>
        ⟨fun h => hno nd hnd hndG i hRi (Or.inl (h ▸ hp)), fun h => hno nd hnd hndG j hRj (Or.inl (h ▸ hp))⟩)
      have h2 := hs nd.w (hl.2 nd hnd).2 (fun p hp =>
        ⟨fun h => hno nd hnd hndG i hRi (Or.inr (h ▸ hp)), fun h => hno nd hnd hndG j hRj (Or.inr (h ▸ hp))⟩)
      show nd.op (nd.u x) (nd.w x) = nd.op (nd.u x') (nd.w x')
      rw [h1, h2]
  have hfi : ∀ x x' : Fin n → Bool, (∀ k, k ≠ i → k ≠ j → x k = x' k) → G.fn x = G.fn x' →
      f x = f x' := by
    intro x x' hxx hg
    rcases hf with h | ⟨a, ha, -, c, hc⟩
    · exact absurd h hnt
    · rw [hc]; show xor (a.fn x) c = xor (a.fn x') c
      rw [hinv a.rk a ha rfl x x' hxx hg]
  have hGv : ∀ (z : Fin n → Bool) (a c : Bool), G.fn (upd z i j a c) = G.op (xor a b) (xor c b') := by
    intro z a c
    simp [Node.fn, hb, hb', upd, Function.update_apply, hij]
  have hag : ∀ (z : Fin n → Bool) (a c a' c' : Bool), ∀ k, k ≠ i → k ≠ j →
      upd z i j a c k = upd z i j a' c' k := by
    intro z a c a' c' k hki hkj
    simp [upd, Function.update_apply, hki, hkj]
  have hpig : ∀ p q r : Bool, p = q ∨ q = r ∨ p = r := by decide
  obtain ⟨⟨z1, h1⟩, ⟨z2, h2⟩, ⟨z3, h3⟩⟩ := hsep i j hij
  rcases hpig (G.op (xor false b) (xor false b')) (G.op (xor false b) (xor true b'))
    (G.op (xor true b) (xor true b')) with h | h | h
  · exact h1 (hfi _ _ (hag z1 _ _ _ _) (by rw [hGv, hGv]; exact h))
  · exact h2 (hfi _ _ (hag z2 _ _ _ _) (by rw [hGv, hGv]; exact h))
  · exact h3 (hfi _ _ (hag z3 _ _ _ _) (by rw [hGv, hGv]; exact h))

/-- **The base floor.** A symmetric function whose value vector has a window with three different pairs
needs `2 n - 3` gates. -/
theorem base : ∀ n, 2 ≤ n → ∀ v : ℕ → Bool, Cls n v → ∀ l : List (Node n), Net l →
    Computes l (fun x => v (cnt x)) → 2 * n ≤ l.length + 3 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn v hcls
    by_cases hn2 : n + 1 = 2
    · intro l hl hf
      have hn1 : n = 1 := by omega
      subst hn1
      have hnc : NC v := by
        rcases hcls with ⟨-, h⟩ | ⟨m, hm, -⟩
        · exact h
        · omega
      have hne : l ≠ [] := by
        rintro rfl
        obtain ⟨r, h | ⟨a, ha, -⟩⟩ := hf
        · exact sym2_not_triv v hnc h
        · simp at ha
      have := List.length_pos_iff.2 hne
      omega
    · have hgood : ∃ m, m + 3 ≤ n + 1 ∧ Win v m := by
        rcases hcls with ⟨h, -⟩ | h
        · exact absurd h hn2
        · exact h
      obtain ⟨m, hm, hw⟩ := hgood
      have hsep : ∀ i j : Fin (n + 1), i ≠ j → Sep (fun x => v (cnt x)) i j :=
        fun i j hij => sep_of_win v m hm hw i j hij
      obtain ⟨c, hc⟩ := cls_restrict n v (by omega) ⟨m, hm, hw⟩
      have hstep : ∀ L, ∀ l : List (Node (n + 1)), l.length = L → Net l →
          Computes l (fun x => v (cnt x)) → 2 * (n + 1) ≤ L + 3 := by
        intro L
        induction L using Nat.strong_induction_on with
        | _ L ihL =>
          intro l hL hl hf
          rcases first_gate (by omega) _ hsep l hl hf with
            ⟨nd, hnd, hred⟩ | ⟨G, hG, nd2, h2, hne, p, hGp, h2p⟩
          · obtain ⟨hnet, key, hlen⟩ := prune l hl nd hnd hred
            obtain ⟨r, hr⟩ := hf
            have := ihL (l.erase nd).length (by omega) _ rfl hnet ⟨r, key _ _ hr⟩
            omega
          · have hσ := litMap_ins (n := n) p c
            have hσp : ∀ y, ins p c y p = c := fun y => ins_same p c y
            have hl' := hl.pull hσ
            have r1 := reads_pull hl hσ hG hGp hσp
            have r2 := reads_pull hl hσ h2 h2p hσp
            obtain ⟨hnet1, key1, hlen1⟩ := prune _ hl' _ (List.mem_map.2 ⟨G, hG, rfl⟩) r1
            have hne' : nd2.pull (ins p c) ≠ G.pull (ins p c) := by
              intro h
              have hrk : (nd2.pull (ins p c)).rk = (G.pull (ins p c)).rk := congrArg Node.rk h
              exact hne (rk_inj hl h2 hG hrk)
            have hm2 : nd2.pull (ins p c) ∈ (l.map (Node.pull (ins p c))).erase (G.pull (ins p c)) :=
              (List.mem_erase_of_ne hne').2 (List.mem_map.2 ⟨nd2, h2, rfl⟩)
            obtain ⟨hnet2, key2, hlen2⟩ := prune _ hnet1 _ hm2 (key1 _ _ r2)
            obtain ⟨r, hr⟩ := hf
            have hcomp : Computes (((l.map (Node.pull (ins p c))).erase (G.pull (ins p c))).erase
                (nd2.pull (ins p c))) (fun y => (fun t => v (t + c.toNat)) (cnt y)) := by
              refine ⟨r, key2 _ _ (key1 _ _ ?_)⟩
              have h := hr.pull hσ
              have e : (fun y => (fun x => v (cnt x)) (ins p c y)) =
                  fun y => (fun t => v (t + c.toNat)) (cnt y) := by
                funext y; show v (cnt (ins p c y)) = v (cnt y + c.toNat); rw [cnt_ins]
              rw [← e]; exact h
            have h3 := ih (by omega) _ hc _ hnet2 hcomp
            have hlm : (l.map (Node.pull (ins p c))).length = l.length := List.length_map _
            omega
      intro l hl hf
      exact hstep _ l rfl hl hf

private theorem wm__gh_jkivilin_0f76ee98_2 : True := trivial

theorem cnt_eq_card (x : Fin n → Bool) : cnt x = (Finset.univ.filter (fun i => x i = true)).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> simp

/-- Deciding whether the number of ones is `r` mod 3 needs at least `2 n - 3` two-input gates. -/
theorem mod3_two_n (n r s : ℕ) (hr : r < 3)
    (h : HasBinarySize n (fun x => decide (cnt x % 3 = r)) s) : 2 * n ≤ s + 3 := by
  by_cases hn : n < 2
  · omega
  obtain ⟨l, hnet, hcomp, hlen⟩ := of_size h
  have hcls : Cls n (fun t => decide (t % 3 = r)) := by
    by_cases h2 : n = 2
    · refine Or.inl ⟨h2, ?_⟩
      unfold NC
      interval_cases r <;> decide
    · refine Or.inr ⟨0, by omega, ?_⟩
      unfold Win
      interval_cases r <;> decide
  have := base n (by omega) _ hcls l hnet hcomp
  omega


/-! ### Least nets -/

theorem Twin.symm {g h : Fn n} (h1 : Twin g h) : Twin h g := by
  obtain ⟨b, rfl⟩ := h1
  exact ⟨b, by funext x; simp [Bool.xor_assoc]⟩

theorem Avail.twin {l : List (Node n)} {r : ℕ} {g g' : Fn n} (h : Avail l r g) (ht : Twin g g') :
    Avail l r g' := by
  rcases h with h | ⟨a, ha, har, hat⟩
  · exact Or.inl (h.twin ht)
  · exact Or.inr ⟨a, ha, har, hat.trans ht⟩

def Min (l : List (Node n)) (f : Fn n) : Prop :=
  Net l ∧ Computes l f ∧ ∀ l' : List (Node n), Net l' → Computes l' f → l.length ≤ l'.length

theorem exists_min_net {l : List (Node n)} {f : Fn n} (hl : Net l) (hf : Computes l f) :
    ∃ l0, Min l0 f ∧ l0.length ≤ l.length := by
  classical
  have hex : ∃ k, ∃ l' : List (Node n), Net l' ∧ Computes l' f ∧ l'.length = k := ⟨_, l, hl, hf, rfl⟩
  obtain ⟨l0, h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨l0, ⟨h1, h2, ?_⟩, ?_⟩
  · intro l' hl' hf'
    rw [h3]; exact Nat.find_min' hex ⟨l', hl', hf', rfl⟩
  · rw [h3]; exact Nat.find_min' hex ⟨l, hl, hf, rfl⟩

/-- `a` has `nd` as a source. -/
def Uses (a nd : Node n) : Prop := Twin nd.fn a.u ∨ Twin nd.fn a.w

theorem Min.no_erase {l : List (Node n)} {f : Fn n} (h : Min l f) {nd : Node n} (hnd : nd ∈ l) :
    ¬ Avail l nd.rk nd.fn := by
  intro hav
  obtain ⟨hnet, key, hlen⟩ := prune l h.1 nd hnd hav
  obtain ⟨r, hr⟩ := h.2.1
  have := h.2.2 _ hnet ⟨r, key _ _ hr⟩
  omega

/-- In a least net every node is the output or a source of a node of larger rank. -/
theorem Min.succ {l : List (Node n)} {f : Fn n} (h : Min l f) {nd : Node n} (hnd : nd ∈ l) :
    Twin nd.fn f ∨ ∃ a ∈ l, nd.rk < a.rk ∧ Uses a nd := by
  by_contra hno
  push_neg at hno
  obtain ⟨hnf, hnu⟩ := hno
  have key : ∀ r g, Avail l r g → (nd.rk < r → ¬ Twin nd.fn g) → Avail (l.erase nd) r g := by
    rintro r g (h1 | ⟨b, hb, hbr, hbt⟩) hx
    · exact Or.inl h1
    · by_cases hbn : b = nd
      · exfalso; rw [hbn] at hbr hbt; exact hx hbr hbt
      · exact Or.inr ⟨b, (List.mem_erase_of_ne hbn).2 hb, hbr, hbt⟩
  have hnet : Net (l.erase nd) := by
    refine ⟨h.1.1.sublist ((List.erase_sublist).map _), ?_⟩
    intro a ha
    have ha' := List.mem_of_mem_erase ha
    exact ⟨key _ _ (h.1.2 a ha').1 (fun hr ht => hnu a ha' hr (Or.inl ht)),
      key _ _ (h.1.2 a ha').2 (fun hr ht => hnu a ha' hr (Or.inr ht))⟩
  obtain ⟨r, hr⟩ := h.2.1
  have := h.2.2 _ hnet ⟨r, key r f hr (fun _ ht => hnf ht)⟩
  rw [List.length_erase_of_mem hnd] at this
  have := List.length_pos_of_mem hnd
  omega

theorem prune_list (ers : List (Node n)) : ∀ (L : List (Node n)), Net L → ers.Nodup →
    (∀ a ∈ ers, a ∈ L ∧ Avail L a.rk a.fn) →
    ∃ L', Net L' ∧ (∀ r g, Avail L r g → Avail L' r g) ∧ L'.length + ers.length = L.length := by
  induction ers with
  | nil => intro L hL _ _; exact ⟨L, hL, fun _ _ h => h, by simp⟩
  | cons a ers ih =>
    intro L hL hnd hers
    obtain ⟨ha, hav⟩ := hers a (by simp)
    obtain ⟨hnet, key, hlen⟩ := prune L hL a ha hav
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨L', h1, h2, h3⟩ := ih (L.erase a) hnet hnd'.2 (fun b hb => by
      have hb' := hers b (by simp [hb])
      have hba : b ≠ a := fun h => hnd'.1 (h ▸ hb)
      exact ⟨(List.mem_erase_of_ne hba).2 hb'.1, key _ _ hb'.2⟩)
    exact ⟨L', h1, fun r g h => h2 r g (key r g h), by rw [List.length_cons]; omega⟩

/-! ### Substitution by any map: nodes that become constant lose their sources -/

noncomputable def Node.pullc {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) (nd : Node n) : Node m :=
  open Classical in
  if h : ∃ c, (fun y => nd.fn (σ y)) = fun _ => c then
    ⟨fun _ _ => h.choose, fun _ => false, fun _ => false, nd.rk⟩
  else nd.pull σ

theorem pullc_rk {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) (nd : Node n) :
    (nd.pullc σ).rk = nd.rk := by
  unfold Node.pullc; split <;> rfl

theorem pullc_fn {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) (nd : Node n) :
    (nd.pullc σ).fn = fun y => nd.fn (σ y) := by
  unfold Node.pullc
  split
  · rename_i h; exact h.choose_spec.symm
  · rfl

theorem pullc_const {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) (nd : Node n)
    (h : ∃ c, (fun y => nd.fn (σ y)) = fun _ => c) : Triv (nd.pullc σ).u ∧ Triv (nd.pullc σ).w := by
-- github.com/jkivilin/pequalnp-related-findings · counting-mod-3/lean/Mod3.lean · wm__gh_jkivilin_0f76ee98_3
  unfold Node.pullc
  rw [dif_pos h]
  exact ⟨Or.inl ⟨false, rfl⟩, Or.inl ⟨false, rfl⟩⟩

private theorem wm__gh_jkivilin_0f76ee98_3 : True := trivial

theorem pullc_pull {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) (nd : Node n)
    (h : ¬ ∃ c, (fun y => nd.fn (σ y)) = fun _ => c) : nd.pullc σ = nd.pull σ := by
  unfold Node.pullc
  rw [dif_neg h]

/-- The side condition: an input read by a node that stays non-constant is available below it. -/
def PullOK {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) (l : List (Node n)) : Prop :=
  ∀ nd ∈ l, (¬ ∃ c, (fun y => nd.fn (σ y)) = fun _ => c) → ∀ p, Reads nd p →
    Avail (l.map (Node.pullc σ)) nd.rk (fun y => σ y p)

theorem pullc_node {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) {l : List (Node n)} {r : ℕ}
    {b : Node n} (hb : b ∈ l) (hbr : b.rk < r) {g : Fn n} (ht : Twin b.fn g) :
    Avail (l.map (Node.pullc σ)) r (fun y => g (σ y)) := by
  obtain ⟨c, rfl⟩ := ht
  exact Or.inr ⟨b.pullc σ, List.mem_map.2 ⟨b, hb, rfl⟩, by rw [pullc_rk]; exact hbr, c, by rw [pullc_fn]⟩

theorem pullc_srcs {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) {l : List (Node n)} (hl : Net l)
    (H : PullOK σ l) {nd : Node n} (hnd : nd ∈ l) (hc : ¬ ∃ c, (fun y => nd.fn (σ y)) = fun _ => c) :
    Avail (l.map (Node.pullc σ)) nd.rk (fun y => nd.u (σ y)) ∧
      Avail (l.map (Node.pullc σ)) nd.rk (fun y => nd.w (σ y)) := by
  have aux : ∀ s : Fn n, Avail l nd.rk s → (∀ p, Lit p s → Reads nd p) →
      Avail (l.map (Node.pullc σ)) nd.rk (fun y => s (σ y)) := by
    rintro s ((⟨c, rfl⟩ | ⟨p, c, hs⟩) | ⟨b, hb, hbr, ht⟩) hR
    · exact Or.inl (Or.inl ⟨c, rfl⟩)
    · have h1 := H nd hnd hc p (hR p ⟨c, hs⟩)
      rw [hs]; exact h1.twin ⟨c, rfl⟩
    · exact pullc_node σ hb hbr ht
  exact ⟨aux _ (hl.2 nd hnd).1 (fun p hp => Or.inl hp), aux _ (hl.2 nd hnd).2 (fun p hp => Or.inr hp)⟩

theorem pullc_net {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) {l : List (Node n)} (hl : Net l)
    (H : PullOK σ l) : Net (l.map (Node.pullc σ)) := by
  refine ⟨?_, ?_⟩
  · have : (l.map (Node.pullc σ)).map Node.rk = l.map Node.rk := by
      rw [List.map_map]; exact List.map_congr_left (fun a _ => pullc_rk σ a)
    rw [this]; exact hl.1
  · intro a ha
    obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 ha
    rw [pullc_rk]
    by_cases hc : ∃ c, (fun y => nd.fn (σ y)) = fun _ => c
    · exact ⟨Or.inl (pullc_const σ nd hc).1, Or.inl (pullc_const σ nd hc).2⟩
    · rw [pullc_pull σ nd hc]; exact pullc_srcs σ hl H hnd hc

/-- A node with a source that becomes constant can be erased. -/
theorem pullc_erasable {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) {l : List (Node n)} (hl : Net l)
    (H : PullOK σ l) {nd : Node n} (hnd : nd ∈ l)
    (hsrc : (∃ c, (fun y => nd.u (σ y)) = fun _ => c) ∨ (∃ c, (fun y => nd.w (σ y)) = fun _ => c)) :
    Avail (l.map (Node.pullc σ)) nd.rk (nd.pullc σ).fn := by
  rw [pullc_fn]
  by_cases hc : ∃ c, (fun y => nd.fn (σ y)) = fun _ => c
  · obtain ⟨c, hc⟩ := hc; rw [hc]; exact Or.inl (Or.inl ⟨c, rfl⟩)
  · obtain ⟨hu, hw⟩ := pullc_srcs σ hl H hnd hc
    rcases hsrc with ⟨c, h⟩ | ⟨c, h⟩
    · have e : (fun y => nd.fn (σ y)) = fun y => nd.op c (nd.w (σ y)) := by
        funext y
        have h' : nd.u (σ y) = c := congrFun h y
        show nd.op (nd.u (σ y)) (nd.w (σ y)) = _
        rw [h']
      rw [e]; exact hw.post (nd.op c)
    · have e : (fun y => nd.fn (σ y)) = fun y => nd.op (nd.u (σ y)) c := by
        funext y
        have h' : nd.w (σ y) = c := congrFun h y
        show nd.op (nd.u (σ y)) (nd.w (σ y)) = _
        rw [h']
      rw [e]; exact hu.post (fun t => nd.op t c)

theorem pull_erase {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) {l : List (Node n)} (hl : Net l)
    (H : PullOK σ l) {f : Fn n} (hf : Computes l f) (hnt : ¬ Triv f) (ers : List (Node n))
    (hnd : ers.Nodup)
    (hers : ∀ a ∈ ers, a ∈ l ∧ Avail (l.map (Node.pullc σ)) a.rk (a.pullc σ).fn) :
    ∃ l' : List (Node m), Net l' ∧ Computes l' (fun y => f (σ y)) ∧
      l'.length + ers.length = l.length := by
  have hnet := pullc_net σ hl H
  have hnd' : (ers.map (Node.pullc σ)).Nodup := by
    apply List.Nodup.map_on _ hnd
    intro a ha b hb hab
    exact rk_inj hl (hers a ha).1 (hers b hb).1 (by rw [← pullc_rk σ a, ← pullc_rk σ b, hab])
  obtain ⟨L', h1, h2, h4⟩ := prune_list (ers.map (Node.pullc σ)) _ hnet hnd' (by
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact ⟨List.mem_map.2 ⟨a, (hers a ha).1, rfl⟩, by rw [pullc_rk]; exact (hers a ha).2⟩)
  obtain ⟨r, hr⟩ := hf
  refine ⟨L', h1, ⟨r, h2 _ _ ?_⟩, ?_⟩
  · rcases hr with h | ⟨b, hb, hbr, ht⟩
    · exact absurd h hnt
    · exact pullc_node σ hb hbr ht
  · rw [List.length_map, List.length_map] at h4; exact h4

theorem lit_const {m : ℕ} {σ : (Fin m → Bool) → (Fin n → Bool)} {p : Fin n} {c : Bool}
    (hc : ∀ y, σ y p = c) {s : Fn n} (hs : Lit p s) : ∃ d, (fun y => s (σ y)) = fun _ => d := by
  obtain ⟨b, rfl⟩ := hs
  exact ⟨xor c b, by funext y; simp [hc]⟩

theorem twin_const {m : ℕ} {σ : (Fin m → Bool) → (Fin n → Bool)} {g s : Fn n} (ht : Twin g s)
    (hg : ∃ d, (fun y => g (σ y)) = fun _ => d) : ∃ d, (fun y => s (σ y)) = fun _ => d := by
  obtain ⟨b, rfl⟩ := ht
  obtain ⟨d, hd⟩ := hg
  refine ⟨xor d b, funext fun y => ?_⟩
  have h : g (σ y) = d := congrFun hd y
  show xor (g (σ y)) b = xor d b
  rw [h]

theorem fn_const {m : ℕ} {σ : (Fin m → Bool) → (Fin n → Bool)} {nd : Node n}
    (hu : ∃ d, (fun y => nd.u (σ y)) = fun _ => d) (hw : ∃ d, (fun y => nd.w (σ y)) = fun _ => d) :
    ∃ d, (fun y => nd.fn (σ y)) = fun _ => d := by
  obtain ⟨d, hd⟩ := hu
  obtain ⟨d', hd'⟩ := hw
  refine ⟨nd.op d d', funext fun y => ?_⟩
  have h : nd.u (σ y) = d := congrFun hd y
  have h' : nd.w (σ y) = d' := congrFun hd' y
  show nd.op (nd.u (σ y)) (nd.w (σ y)) = _
  rw [h, h']

theorem op_cases (op : Bool → Bool → Bool) : (∀ a b, op a b = op false b) ∨ (∀ a b, op a b = op a false) ∨
    (∃ γ, ∀ a b, op a b = xor (xor a b) γ) ∨
    ((∃ t c, ∀ s, op t s = c) ∧ (∃ t c, ∀ s, op s t = c)) := by
  obtain ⟨p, hp⟩ : ∃ p, op false false = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, op false true = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, op true false = r := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, op true true = s := ⟨_, rfl⟩
  have h : ∀ a b, op a b = if a then (if b then s else r) else (if b then q else p) := by
    intro a b; cases a <;> cases b <;> simp [*]
  simp only [h]
  clear h hp hq hr hs
  revert p q r s
  decide

/-! ### Case (a): an input with three readers, or with two readers one of which can be killed -/

def KillAt (N : Node n) (p : Fin n) : Prop :=
  (Lit p N.u ∧ ∃ t c, ∀ s, N.op t s = c) ∨ (Lit p N.w ∧ ∃ t c, ∀ s, N.op s t = c)

theorem kill_const {N : Node (n + 1)} {p : Fin (n + 1)} (h : KillAt N p) :
    ∃ c : Bool, ∃ d, (fun y => N.fn (ins p c y)) = fun _ => d := by
  rcases h with ⟨⟨b, hb⟩, t, c0, hk⟩ | ⟨⟨b, hb⟩, t, c0, hk⟩
  · refine ⟨xor t b, c0, funext fun y => ?_⟩
    have h1 : N.u (ins p (xor t b) y) = t := by rw [hb]; simp [ins_same]
    show N.op (N.u _) (N.w _) = c0
    rw [h1]; exact hk _
  · refine ⟨xor t b, c0, funext fun y => ?_⟩
    have h1 : N.w (ins p (xor t b) y) = t := by rw [hb]; simp [ins_same]
    show N.op (N.u _) (N.w _) = c0
    rw [h1]; exact hk _

theorem case_a (v : ℕ → Bool)
    (hnc : ∀ c : Bool, ¬ ∃ d, (fun y : Fin n → Bool => v (cnt y + c.toNat)) = fun _ => d)
    (l : List (Node (n + 1))) (hmin : Min l (fun x => v (cnt x)))
    (hnt : ¬ Triv (fun x : Fin (n + 1) → Bool => v (cnt x)))
    (p : Fin (n + 1)) (N N' : Node (n + 1)) (hN : N ∈ l) (hN' : N' ∈ l) (hNN : N ≠ N')
    (hRN : Reads N p) (hRN' : Reads N' p)
    (h3 : (∃ N'' ∈ l, N'' ≠ N ∧ N'' ≠ N' ∧ Reads N'' p) ∨ KillAt N p) :
    ∃ c : Bool, ∃ l' : List (Node n), Net l' ∧ Computes l' (fun y => v (cnt y + c.toNat)) ∧
      l'.length + 3 ≤ l.length := by
  have hl := hmin.1
  have H : ∀ c, PullOK (ins p c) l := fun c nd _ _ q _ => Or.inl (litMap_ins p c q)
  have er : ∀ c, ∀ a ∈ l, Reads a p → Avail (l.map (Node.pullc (ins p c))) a.rk (a.pullc (ins p c)).fn := by
    intro c a ha hR
    apply pullc_erasable _ hl (H c) ha
    rcases hR with h | h
    · exact Or.inl (lit_const (ins_same p c) h)
    · exact Or.inr (lit_const (ins_same p c) h)
  have e : ∀ c, (fun y => (fun x : Fin (n + 1) → Bool => v (cnt x)) (ins p c y)) =
      fun y => v (cnt y + c.toNat) := by
    intro c; funext y; show v (cnt (ins p c y)) = _; rw [cnt_ins]
  have fin : ∀ c, ∀ ers : List (Node (n + 1)), ers.Nodup →
      (∀ a ∈ ers, a ∈ l ∧ Avail (l.map (Node.pullc (ins p c))) a.rk (a.pullc (ins p c)).fn) →
      ers.length = 3 → ∃ c : Bool, ∃ l' : List (Node n), Net l' ∧
        Computes l' (fun y => v (cnt y + c.toNat)) ∧ l'.length + 3 ≤ l.length := by
    intro c ers hnd hers h3
    obtain ⟨l', h1, h2, h4⟩ := pull_erase (ins p c) hl (H c) hmin.2.1 hnt ers hnd hers
    rw [e c] at h2
    exact ⟨c, l', h1, h2, by omega⟩
  rcases h3 with ⟨N'', hN'', h1, h2, hR''⟩ | hk
  · refine fin false [N, N', N''] ?_ ?_ rfl
    · simp [hNN, Ne.symm h1, Ne.symm h2]
    · intro a ha
      simp at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨hN, er _ _ hN hRN⟩
      · exact ⟨hN', er _ _ hN' hRN'⟩
      · exact ⟨hN'', er _ _ hN'' hR''⟩
  · obtain ⟨c, hNc⟩ := kill_const hk
    have out : ∀ M : Node (n + 1), (∃ d, (fun y => M.fn (ins p c y)) = fun _ => d) →
        ¬ Twin M.fn (fun x => v (cnt x)) := by
      intro M hM ht
      have := twin_const ht hM
      rw [e c] at this
      exact hnc c this
    have user : ∀ M : Node (n + 1), (∃ d, (fun y => M.fn (ins p c y)) = fun _ => d) →
        ∀ a ∈ l, Uses a M → Avail (l.map (Node.pullc (ins p c))) a.rk (a.pullc (ins p c)).fn := by
      intro M hM a ha hu
      apply pullc_erasable _ hl (H c) ha
      rcases hu with h | h
      · exact Or.inl (twin_const h hM)
      · exact Or.inr (twin_const h hM)
    rcases hmin.succ hN with ho | ⟨a, ha, har, hau⟩
    · exact absurd ho (out N hNc)
    have haN : a ≠ N := by rintro rfl; omega
    by_cases haN' : a = N'
    · subst haN'
      have hntN : ¬ Triv N.fn := fun h => hmin.no_erase hN (Or.inl h)
      have bad : ∀ s : Fn (n + 1), Lit p s → Twin N.fn s → False := by
        rintro s ⟨b, rfl⟩ ht
        exact hntN (Triv.twin (Or.inr ⟨p, b, rfl⟩) ht.symm)
      have hac : ∃ d, (fun y => a.fn (ins p c y)) = fun _ => d := by
        rcases hRN' with h | h <;> rcases hau with h' | h'
        · exact absurd h' (fun h' => bad _ h h')
        · exact fn_const (lit_const (ins_same p c) h) (twin_const h' hNc)
        · exact fn_const (twin_const h' hNc) (lit_const (ins_same p c) h)
        · exact absurd h' (fun h' => bad _ h h')
      rcases hmin.succ hN' with ho | ⟨a', ha', har', hau'⟩
      · exact absurd ho (out a hac)
      refine fin c [N, a, a'] ?_ ?_ rfl
      · have h1 : a' ≠ a := by rintro rfl; omega
        have h2 : a' ≠ N := by rintro rfl; omega
        simp [hNN, Ne.symm h1, Ne.symm h2]
      · intro b hb
        simp at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨hN, er _ _ hN hRN⟩
        · exact ⟨hN', er _ _ hN' hRN'⟩
        · exact ⟨ha', user _ hac _ ha' hau'⟩
    · refine fin c [N, N', a] ?_ ?_ rfl
      · simp [hNN, Ne.symm haN, Ne.symm haN']
      · intro b hb
        simp at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨hN, er _ _ hN hRN⟩
        · exact ⟨hN', er _ _ hN' hRN'⟩
        · exact ⟨ha, user _ hNc _ ha hau⟩

/-! ### Two inputs set to different values, chosen by a wire -/

theorem ins_succAbove (p : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) (k : Fin n) :
    ins p c y (p.succAbove k) = y k := by
  simp [ins]

def tau (i : Fin (n + 2)) (j' : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 2) → Bool :=
  ins i b (ins j' (!b) y)

theorem tau_i (i : Fin (n + 2)) (j' : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : tau i j' b y i = b :=
  ins_same _ _ _

theorem tau_j (i : Fin (n + 2)) (j' : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    tau i j' b y (i.succAbove j') = !b := by
  unfold tau; rw [ins_succAbove, ins_same]

-- github.com/jkivilin/pequalnp-related-findings · counting-mod-3/lean/Mod3.lean · wm__gh_jkivilin_0f76ee98_4
private theorem wm__gh_jkivilin_0f76ee98_4 : True := trivial

theorem tau_other (i : Fin (n + 2)) (j' : Fin (n + 1)) (b b' : Bool) (y : Fin n → Bool) {q : Fin (n + 2)}
    (hqi : q ≠ i) (hqj : q ≠ i.succAbove j') : tau i j' b y q = tau i j' b' y q := by
  obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hqi
  have hq' : q' ≠ j' := fun h => hqj (by rw [h])
  obtain ⟨q'', rfl⟩ := Fin.exists_succAbove_eq hq'
  unfold tau
  rw [ins_succAbove, ins_succAbove, ins_succAbove, ins_succAbove]

theorem tau_triv (i : Fin (n + 2)) (j' : Fin (n + 1)) (b : Bool) (q : Fin (n + 2)) :
    Triv (fun y : Fin n → Bool => tau i j' b y q) :=
  (litMap_ins i b q).pull (litMap_ins j' (!b))

theorem cnt_tau (i : Fin (n + 2)) (j' : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    cnt (tau i j' b y) = cnt y + 1 := by
  unfold tau; rw [cnt_ins, cnt_ins]; cases b <;> simp

/-- `A = x_i + x_j`, `C = x_j + E`; nobody else reads `x_j`; other readers of `x_i` lie above `C`. -/
structure Cfg (l : List (Node n)) (i j : Fin n) (A C : Node n) (E : Fn n) (cA cC : Bool) : Prop where
  hij : i ≠ j
  hA : A ∈ l
  hC : C ∈ l
  hAC : A ≠ C
  hAmin : ∀ nd ∈ l, A.rk ≤ nd.rk
  hAsrc : (Lit i A.u ∧ Lit j A.w) ∨ (Lit j A.u ∧ Lit i A.w)
  hAfn : ∀ x, A.fn x = xor (xor (x i) (x j)) cA
  hCsrc : (Lit j C.u ∧ C.w = E) ∨ (Lit j C.w ∧ C.u = E)
  hCfn : ∀ x, C.fn x = xor (xor (x j) (E x)) cC
  hRj : ∀ nd ∈ l, Reads nd j → nd = A ∨ nd = C
  hRi : ∀ nd ∈ l, Reads nd i → nd = A ∨ C.rk ≤ nd.rk

theorem Cfg.rkAC {l : List (Node n)} {f : Fn n} (hmin : Min l f) {i j : Fin n} {A C : Node n} {E : Fn n}
    {cA cC : Bool} (cfg : Cfg l i j A C E cA cC) : A.rk < C.rk := by
  have h1 := cfg.hAmin C cfg.hC
  have h2 : A.rk ≠ C.rk := fun h => cfg.hAC (rk_inj hmin.1 cfg.hA cfg.hC h)
  omega

theorem Cfg.hE {l : List (Node n)} {f : Fn n} (hmin : Min l f) {i j : Fin n} {A C : Node n} {E : Fn n}
    {cA cC : Bool} (cfg : Cfg l i j A C E cA cC) :
    Avail l C.rk E ∧ ¬ Lit j E ∧ ¬ Lit i E ∧ ¬ Twin A.fn E := by
  have hntC : ¬ Triv C.fn := fun h => hmin.no_erase cfg.hC (Or.inl h)
  have hnAC : ¬ Twin A.fn C.fn := fun h =>
    hmin.no_erase cfg.hC (Or.inr ⟨A, cfg.hA, cfg.rkAC hmin, h⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases cfg.hCsrc with ⟨-, h⟩ | ⟨-, h⟩
    · rw [← h]; exact (hmin.1.2 C cfg.hC).2
    · rw [← h]; exact (hmin.1.2 C cfg.hC).1
  · rintro ⟨b, hb⟩
    apply hntC
    refine Or.inl ⟨xor b cC, funext fun x => ?_⟩
    rw [cfg.hCfn, hb]
    beta_reduce
    generalize x j = t
    cases t <;> cases b <;> cases cC <;> rfl
  · rintro ⟨b, hb⟩
    apply hnAC
    refine ⟨xor (xor b cA) cC, funext fun x => ?_⟩
    rw [cfg.hCfn, cfg.hAfn, hb]
    beta_reduce
    generalize x j = t
    generalize x i = s
    cases t <;> cases s <;> cases b <;> cases cA <;> cases cC <;> rfl
  · rintro ⟨b, hb⟩
    apply hntC
    refine Or.inr ⟨i, xor (xor b cA) cC, funext fun x => ?_⟩
    rw [cfg.hCfn, hb]
    beta_reduce
    rw [cfg.hAfn]
    generalize x j = t
    generalize x i = s
    cases t <;> cases s <;> cases b <;> cases cA <;> cases cC <;> rfl

theorem e2 {l : List (Node (n + 2))} {f : Fn (n + 2)} (hmin : Min l f) {i j : Fin (n + 2)}
    {A C : Node (n + 2)} {E : Fn (n + 2)} {cA cC : Bool} (cfg : Cfg l i j A C E cA cC) (e : Bool) :
    ∃ σ : (Fin n → Bool) → (Fin (n + 2) → Bool), PullOK σ l ∧
      ((fun y => A.fn (σ y)) = fun _ => !cA) ∧ ((fun y => C.fn (σ y)) = fun _ => xor (!e) cC) ∧
      ∀ y, cnt (σ y) = cnt y + 1 := by
  have hl := hmin.1
  obtain ⟨hE, hEj, hEi, -⟩ := cfg.hE hmin
  have hrk := cfg.rkAC hmin
  obtain ⟨hij, hA, hC, hAC, hAmin, hAsrc, hAfn, hCsrc, hCfn, hRj, hRi⟩ := cfg
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  have inv : ∀ r, ∀ nd ∈ l, nd.rk = r → nd.rk < C.rk → ∀ (y : Fin n → Bool) (b b' : Bool),
      nd.fn (tau i j' b y) = nd.fn (tau i j' b' y) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro nd hnd hr hlt y b b'
      by_cases hndA : nd = A
      · rw [hndA, hAfn, hAfn, tau_i, tau_j, tau_i, tau_j]
        cases b <;> cases b' <;> rfl
      have hs : ∀ s : Fn (n + 2), Avail l nd.rk s → (∀ p, Lit p s → Reads nd p) →
          s (tau i j' b y) = s (tau i j' b' y) := by
        rintro s ((⟨c, rfl⟩ | ⟨p, c, rfl⟩) | ⟨a, ha, har, c, rfl⟩) hlit
        · rfl
        · have hR := hlit p ⟨c, rfl⟩
          have hpi : p ≠ i := by
            rintro rfl
            rcases hRi nd hnd hR with h | h
            · exact hndA h
            · omega
          have hpj : p ≠ i.succAbove j' := by
            rintro rfl
            rcases hRj nd hnd hR with h | h
            · exact hndA h
            · rw [h] at hlt; omega
          show xor (tau i j' b y p) c = xor (tau i j' b' y p) c
          rw [tau_other i j' b b' y hpi hpj]
        · show xor (a.fn (tau i j' b y)) c = xor (a.fn (tau i j' b' y)) c
          rw [ih a.rk (by omega) a ha rfl (by omega) y b b']
      show nd.op (nd.u _) (nd.w _) = nd.op (nd.u _) (nd.w _)
      rw [hs nd.u (hl.2 nd hnd).1 (fun p hp => Or.inl hp), hs nd.w (hl.2 nd hnd).2 (fun p hp => Or.inr hp)]
  have hEinv : ∀ (y : Fin n → Bool) (b b' : Bool), E (tau i j' b y) = E (tau i j' b' y) := by
    intro y b b'
    rcases hE with (⟨c, hc⟩ | ⟨p, c, hc⟩) | ⟨a, ha, har, c, hc⟩
    · rw [hc]
    · have hpi : p ≠ i := fun h => hEi ⟨c, h ▸ hc⟩
      have hpj : p ≠ i.succAbove j' := fun h => hEj ⟨c, h ▸ hc⟩
      rw [hc]
      show xor (tau i j' b y p) c = xor (tau i j' b' y p) c
      rw [tau_other i j' b b' y hpi hpj]
    · rw [hc]
      show xor (a.fn (tau i j' b y)) c = xor (a.fn (tau i j' b' y)) c
      rw [inv a.rk a ha rfl har y b b']
  obtain ⟨σ, hσ⟩ : ∃ σ : (Fin n → Bool) → (Fin (n + 2) → Bool),
      σ = fun y => tau i j' (xor (E (tau i j' false y)) e) y := ⟨_, rfl⟩
  have hσE : ∀ y, E (σ y) = E (tau i j' false y) := by
    intro y; rw [hσ]; exact hEinv y _ _
  have hσi : ∀ y, σ y i = xor (E (σ y)) e := by
    intro y; rw [hσE]; rw [hσ]; exact tau_i _ _ _ _
  have hσj : ∀ y, σ y (i.succAbove j') = !(xor (E (σ y)) e) := by
    intro y; rw [hσE]; rw [hσ]; exact tau_j _ _ _ _
  have hσo : ∀ q, q ≠ i → q ≠ i.succAbove j' → Triv (fun y => σ y q) := by
    intro q hqi hqj
    have : (fun y => σ y q) = fun y => tau i j' false y q := by
      funext y; rw [hσ]; exact tau_other i j' _ _ y hqi hqj
    rw [this]; exact tau_triv i j' false q
  have hAc : (fun y => A.fn (σ y)) = fun _ => !cA := by
    funext y
    rw [hAfn, hσi, hσj]
    generalize xor (E (σ y)) e = t
    cases t <;> cases cA <;> rfl
  have hCc : (fun y => C.fn (σ y)) = fun _ => xor (!e) cC := by
    funext y
    rw [hCfn, hσj]
    generalize E (σ y) = t
    cases t <;> cases e <;> cases cC <;> rfl
  refine ⟨σ, ?_, hAc, hCc, fun y => by rw [hσ]; exact cnt_tau _ _ _ _⟩
  intro nd hnd hnc p hR
  by_cases hpi : p = i
  · subst hpi
    rcases hRi nd hnd hR with rfl | hlt
    · exact absurd ⟨_, hAc⟩ hnc
    · have h1 : (fun y => σ y p) = fun y => xor (E (σ y)) e := funext hσi
      rw [h1]
      refine Avail.twin ?_ ⟨e, rfl⟩
      rcases hE with (⟨c, hc⟩ | ⟨q, c, hc⟩) | ⟨a, ha, har, ht⟩
      · rw [hc]; exact Or.inl (Or.inl ⟨c, rfl⟩)
      · have hqi : q ≠ p := fun h => hEi ⟨c, h ▸ hc⟩
        have hqj : q ≠ p.succAbove j' := fun h => hEj ⟨c, h ▸ hc⟩
        rw [hc]; exact Or.inl ((hσo q hqi hqj).twin ⟨c, rfl⟩)
      · exact pullc_node σ ha (by omega) ht
  · by_cases hpj : p = i.succAbove j'
    · subst hpj
      rcases hRj nd hnd hR with rfl | rfl
      · exact absurd ⟨_, hAc⟩ hnc
      · exact absurd ⟨_, hCc⟩ hnc
    · exact Or.inl (hσo p hpi hpj)

theorem Min.twin_eq {l : List (Node n)} {f : Fn n} (h : Min l f) {a b : Node n} (ha : a ∈ l) (hb : b ∈ l)
    (ht : Twin a.fn b.fn) : a = b := by
  by_contra hne
  have hrk : a.rk ≠ b.rk := fun h' => hne (rk_inj h.1 ha hb h')
  rcases Nat.lt_or_gt_of_ne hrk with h1 | h1
  · exact h.no_erase hb (Or.inr ⟨a, ha, h1, ht⟩)
  · exact h.no_erase ha (Or.inr ⟨b, hb, h1, ht.symm⟩)

theorem Min.uses_rk {l : List (Node n)} {f : Fn n} (h : Min l f) {a nd : Node n} (ha : a ∈ l)
    (hnd : nd ∈ l) (hu : Uses a nd) : nd.rk < a.rk := by
  have aux : ∀ s : Fn n, Avail l a.rk s → Twin nd.fn s → nd.rk < a.rk := by
    rintro s (hs | ⟨b, hb, hbr, hbt⟩) ht
    · exact absurd (Or.inl (hs.twin ht.symm)) (h.no_erase hnd)
    · have := h.twin_eq hb hnd (hbt.trans ht.symm)
      rw [← this]; exact hbr
  rcases hu with hu | hu
  · exact aux _ (h.1.2 a ha).1 hu
  · exact aux _ (h.1.2 a ha).2 hu

theorem two_const {m : ℕ} {σ : (Fin m → Bool) → (Fin n → Bool)} {l : List (Node n)} {f : Fn n}
    (h : Min l f) {x y z : Node n} (hx : x ∈ l) (hz : z ∈ l) (hxz : x ≠ z) (hyx : Uses y x)
    (hyz : Uses y z) (hxc : ∃ d, (fun t => x.fn (σ t)) = fun _ => d)
    (hzc : ∃ d, (fun t => z.fn (σ t)) = fun _ => d) : ∃ d, (fun t => y.fn (σ t)) = fun _ => d := by
  rcases hyx with h1 | h1 <;> rcases hyz with h2 | h2
  · exact absurd (h.twin_eq hx hz (h1.trans h2.symm)) hxz
  · exact fn_const (twin_const h1 hxc) (twin_const h2 hzc)
  · exact fn_const (twin_const h2 hzc) (twin_const h1 hxc)
  · exact absurd (h.twin_eq hx hz (h1.trans h2.symm)) hxz

theorem ne_of_rk_lt {a b : Node n} (h : a.rk < b.rk) : a ≠ b := by
  rintro rfl; omega

theorem nodup5 {α : Type} {a b c d e : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp [*]

theorem mem5 {α : Type} {P : α → Prop} {a b c d e : α} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (he : P e) : ∀ z ∈ [a, b, c, d, e], P z := by
  intro z hz
  simp at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- What the substitution of `e2` provides. -/
structure Pack {m : ℕ} (σ : (Fin m → Bool) → (Fin n → Bool)) (l : List (Node n)) (A C : Node n) : Prop where
  ok : PullOK σ l
  hA : ∃ d, (fun y => A.fn (σ y)) = fun _ => d
  hC : ∃ d, (fun y => C.fn (σ y)) = fun _ => d
  hcnt : ∀ y, cnt (σ y) = cnt y + 1

theorem fin5 (v : ℕ → Bool) {l : List (Node (n + 2))} (hmin : Min l (fun x => v (cnt x)))
    (hnt : ¬ Triv (fun x : Fin (n + 2) → Bool => v (cnt x))) {A C : Node (n + 2)}
    {σ : (Fin n → Bool) → (Fin (n + 2) → Bool)} (pk : Pack σ l A C) (ers : List (Node (n + 2)))
    (hnd : ers.Nodup)
    (hers : ∀ a ∈ ers, a ∈ l ∧ Avail (l.map (Node.pullc σ)) a.rk (a.pullc σ).fn)
    (h5 : ers.length = 5) :
    ∃ l' : List (Node n), Net l' ∧ Computes l' (fun y => v (cnt y + 1)) ∧ l'.length + 5 ≤ l.length := by
  obtain ⟨l', h1, h2, h4⟩ := pull_erase σ hmin.1 pk.ok hmin.2.1 hnt ers hnd hers
  have e : (fun y => (fun x : Fin (n + 2) → Bool => v (cnt x)) (σ y)) = fun y => v (cnt y + 1) := by
    funext y; show v (cnt (σ y)) = _; rw [pk.hcnt]
  rw [e] at h2
  exact ⟨l', h1, h2, by omega⟩

theorem er_const {m : ℕ} {σ : (Fin m → Bool) → (Fin n → Bool)} {l : List (Node n)} {a : Node n}
    (hc : ∃ d, (fun y => a.fn (σ y)) = fun _ => d) :
    Avail (l.map (Node.pullc σ)) a.rk (a.pullc σ).fn := by
  obtain ⟨d, hd⟩ := hc
  rw [pullc_fn, hd]; exact Or.inl (Or.inl ⟨d, rfl⟩)

theorem er_user {m : ℕ} {σ : (Fin m → Bool) → (Fin n → Bool)} {l : List (Node n)} (hl : Net l)
    (H : PullOK σ l) {M a : Node n} (hM : ∃ d, (fun y => M.fn (σ y)) = fun _ => d) (ha : a ∈ l)
    (hu : Uses a M) : Avail (l.map (Node.pullc σ)) a.rk (a.pullc σ).fn := by
  apply pullc_erasable σ hl H ha
  rcases hu with h | h
  · exact Or.inl (twin_const h hM)
  · exact Or.inr (twin_const h hM)

/-- Four nodes to erase and a constant one among them above `C` give a fifth. -/
theorem ext5 (v : ℕ → Bool) (hnc : ¬ ∃ d, (fun y : Fin n → Bool => v (cnt y + 1)) = fun _ => d)
    {l : List (Node (n + 2))} (hmin : Min l (fun x => v (cnt x)))
    (hnt : ¬ Triv (fun x : Fin (n + 2) → Bool => v (cnt x))) {A C : Node (n + 2)} (hA : A ∈ l)
    (hC : C ∈ l) (hAC : A.rk < C.rk) {σ : (Fin n → Bool) → (Fin (n + 2) → Bool)} (pk : Pack σ l A C)
-- github.com/jkivilin/pequalnp-related-findings · counting-mod-3/lean/Mod3.lean · wm__gh_jkivilin_0f76ee98_5
    {x y : Node (n + 2)} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) (hxC : C.rk < x.rk) (hyA : y ≠ A)
    (hyC : y ≠ C) (hxc : ∃ d, (fun t => x.fn (σ t)) = fun _ => d)
    (hye : Avail (l.map (Node.pullc σ)) y.rk (y.pullc σ).fn)
    (hyx : Uses y x → ∃ d, (fun t => y.fn (σ t)) = fun _ => d) :
    ∃ l' : List (Node n), Net l' ∧ Computes l' (fun y => v (cnt y + 1)) ∧ l'.length + 5 ≤ l.length := by
  have out : ∀ M : Node (n + 2), (∃ d, (fun t => M.fn (σ t)) = fun _ => d) →
      ¬ Twin M.fn (fun x => v (cnt x)) := by
    intro M hM ht
    obtain ⟨d, hd⟩ := twin_const ht hM
    apply hnc
    refine ⟨d, funext fun t => ?_⟩
    have := congrFun hd t
    simp only [pk.hcnt] at this
    exact this
  rcases hmin.succ hx with ho | ⟨d, hd, hdr, hdu⟩
  · exact absurd ho (out x hxc)
  by_cases hdy : d = y
  · subst hdy
    have hdc := hyx hdu
    rcases hmin.succ hd with ho | ⟨d', hd', hdr', hdu'⟩
    · exact absurd ho (out d hdc)
    refine fin5 v hmin hnt pk [A, C, x, d, d'] ?_ ?_ rfl
    · exact nodup5 (ne_of_rk_lt hAC) (ne_of_rk_lt (by omega)) (Ne.symm hyA) (ne_of_rk_lt (by omega))
        (ne_of_rk_lt hxC) (Ne.symm hyC) (ne_of_rk_lt (by omega)) hxy (ne_of_rk_lt (by omega))
        (ne_of_rk_lt hdr')
    · exact mem5 (P := fun a => a ∈ l ∧ Avail (l.map (Node.pullc σ)) a.rk (a.pullc σ).fn)
        ⟨hA, er_const pk.hA⟩ ⟨hC, er_const pk.hC⟩ ⟨hx, er_const hxc⟩ ⟨hd, hye⟩
        ⟨hd', er_user hmin.1 pk.ok hdc hd' hdu'⟩
  · refine fin5 v hmin hnt pk [A, C, x, y, d] ?_ ?_ rfl
    · exact nodup5 (ne_of_rk_lt hAC) (ne_of_rk_lt (by omega)) (Ne.symm hyA) (ne_of_rk_lt (by omega))
        (ne_of_rk_lt hxC) (Ne.symm hyC) (ne_of_rk_lt (by omega)) hxy (ne_of_rk_lt hdr)
        (Ne.symm hdy)
    · exact mem5 (P := fun a => a ∈ l ∧ Avail (l.map (Node.pullc σ)) a.rk (a.pullc σ).fn)
        ⟨hA, er_const pk.hA⟩ ⟨hC, er_const pk.hC⟩ ⟨hx, er_const hxc⟩ ⟨hy, hye⟩
        ⟨hd, er_user hmin.1 pk.ok hxc hd hdu⟩

/-- A value of `C` makes `H` constant. -/
def KillBy (H C : Node n) : Prop :=
  (Twin C.fn H.u ∧ ∃ t c, ∀ s, H.op t s = c) ∨ (Twin C.fn H.w ∧ ∃ t c, ∀ s, H.op s t = c)

/-- Cases 1 and 2: five nodes go, unless `C` has one user that it cannot kill, or `A` and `C` have one
common user and no other. -/
theorem e2_count (v : ℕ → Bool) (hnc : ¬ ∃ d, (fun y : Fin n → Bool => v (cnt y + 1)) = fun _ => d)
    {l : List (Node (n + 2))} (hmin : Min l (fun x => v (cnt x)))
    (hnt : ¬ Triv (fun x : Fin (n + 2) → Bool => v (cnt x))) {i j : Fin (n + 2)}
    {A C : Node (n + 2)} {E : Fn (n + 2)} {cA cC : Bool} (cfg : Cfg l i j A C E cA cC) :
    (∃ l' : List (Node n), Net l' ∧ Computes l' (fun y => v (cnt y + 1)) ∧ l'.length + 5 ≤ l.length) ∨
    (∃ H ∈ l, Uses H C ∧ (∀ a ∈ l, Uses a C → a = H) ∧ ¬ KillBy H C) ∨
    (∃ G ∈ l, Uses G A ∧ Uses G C ∧ (∀ a ∈ l, Uses a A → a = G) ∧ (∀ a ∈ l, Uses a C → a = G) ∧
      KillBy G C) := by
  by_cases hNT : ∃ H ∈ l, Uses H C ∧ (∀ a ∈ l, Uses a C → a = H) ∧ ¬ KillBy H C
  · exact Or.inr (Or.inl hNT)
  push_neg at hNT
  have hl := hmin.1
  have hA := cfg.hA
  have hC := cfg.hC
  have hrk := cfg.rkAC hmin
  have hntA : ¬ Triv A.fn := fun h => hmin.no_erase hA (Or.inl h)
  have hnCA : ¬ Uses C A := by
    have hE := (cfg.hE hmin).2.2.2
    have bad : ∀ s : Fn (n + 2), Lit j s → Twin A.fn s → False := by
      rintro s ⟨b, rfl⟩ ht
      exact hntA (Triv.twin (Or.inr ⟨j, b, rfl⟩) ht.symm)
    rcases cfg.hCsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rintro (h | h)
      · exact bad _ h1 h
      · rw [h2] at h; exact hE h
    · rintro (h | h)
      · rw [h2] at h; exact hE h
      · exact bad _ h1 h
  have mk : ∀ e, ∃ σ : (Fin n → Bool) → (Fin (n + 2) → Bool), Pack σ l A C ∧
      (fun y => C.fn (σ y)) = fun _ => xor (!e) cC := by
    intro e
    obtain ⟨σ, h1, h2, h3, h4⟩ := e2 hmin cfg e
    exact ⟨σ, ⟨h1, ⟨_, h2⟩, ⟨_, h3⟩, h4⟩, h3⟩
  obtain ⟨σ, pk, -⟩ := mk false
  have out : ∀ M : Node (n + 2), (∃ d, (fun t => M.fn (σ t)) = fun _ => d) →
      ¬ Twin M.fn (fun x => v (cnt x)) := by
    intro M hM ht
    obtain ⟨d, hd⟩ := twin_const ht hM
    apply hnc
    refine ⟨d, funext fun t => ?_⟩
    have := congrFun hd t
    simp only [pk.hcnt] at this
    exact this
  rcases hmin.succ hA with ho | ⟨a1, ha1, har1, hau1⟩
  · exact absurd ho (out A pk.hA)
  rcases hmin.succ hC with ho | ⟨c1, hc1, hcr1, hcu1⟩
  · exact absurd ho (out C pk.hC)
  have ha1C : a1 ≠ C := fun h => hnCA (h ▸ hau1)
  have userNe : ∀ g ∈ l, Uses g A ∨ Uses g C → g ≠ A ∧ g ≠ C := by
    intro g hg hu
    rcases hu with hu | hu
    · have := hmin.uses_rk hg hA hu
      exact ⟨Ne.symm (ne_of_rk_lt this), fun h => hnCA (h ▸ hu)⟩
    · have := hmin.uses_rk hg hC hu
      exact ⟨Ne.symm (ne_of_rk_lt (by omega)), Ne.symm (ne_of_rk_lt this)⟩
  have erU : ∀ (σ' : (Fin n → Bool) → (Fin (n + 2) → Bool)), Pack σ' l A C → ∀ g ∈ l,
      Uses g A ∨ Uses g C → Avail (l.map (Node.pullc σ')) g.rk (g.pullc σ').fn := by
    intro σ' pk' g hg hu
    rcases hu with hu | hu
    · exact er_user hl pk'.ok pk'.hA hg hu
    · exact er_user hl pk'.ok pk'.hC hg hu
  by_cases h3 : ∃ g ∈ l, g ≠ a1 ∧ g ≠ c1 ∧ a1 ≠ c1 ∧ (Uses g A ∨ Uses g C)
  · obtain ⟨g, hg, hg1, hg2, h12, hgu⟩ := h3
    left
    refine fin5 v hmin hnt pk [A, C, a1, c1, g] ?_ ?_ rfl
    · exact nodup5 (ne_of_rk_lt hrk) (ne_of_rk_lt har1) (ne_of_rk_lt (by omega))
        (Ne.symm (userNe g hg hgu).1) (Ne.symm ha1C) (ne_of_rk_lt hcr1) (Ne.symm (userNe g hg hgu).2)
        h12 (Ne.symm hg1) (Ne.symm hg2)
    · exact mem5 (P := fun a => a ∈ l ∧ Avail (l.map (Node.pullc σ)) a.rk (a.pullc σ).fn)
        ⟨hA, er_const pk.hA⟩ ⟨hC, er_const pk.hC⟩ ⟨ha1, erU σ pk a1 ha1 (Or.inl hau1)⟩
        ⟨hc1, erU σ pk c1 hc1 (Or.inr hcu1)⟩ ⟨hg, erU σ pk g hg hgu⟩
  push_neg at h3
  by_cases h12 : a1 = c1
  · subst h12
    have hGc : ∃ d, (fun t => a1.fn (σ t)) = fun _ => d :=
      two_const hmin hA hC cfg.hAC hau1 hcu1 pk.hA pk.hC
    by_cases hmore : ∃ g ∈ l, g ≠ a1 ∧ (Uses g A ∨ Uses g C)
    · obtain ⟨g, hg, hga, hgu⟩ := hmore
      left
      refine ext5 v hnc hmin hnt hA hC hrk pk ha1 hg (Ne.symm hga) hcr1 (userNe g hg hgu).1
        (userNe g hg hgu).2 hGc (erU σ pk g hg hgu) ?_
      intro hgG
      rcases hgu with hu | hu
      · exact two_const hmin ha1 hA (Ne.symm (ne_of_rk_lt har1)) hgG hu hGc pk.hA
      · exact two_const hmin ha1 hC (Ne.symm (ne_of_rk_lt hcr1)) hgG hu hGc pk.hC
    · push_neg at hmore
      have hall : ∀ a ∈ l, Uses a C → a = a1 := fun a ha hu => by
        by_contra hne; exact (hmore a ha hne).2 hu
      right; right
      refine ⟨a1, ha1, hau1, hcu1, ?_, hall, hNT a1 ha1 hcu1 hall⟩
      intro a ha hu
      by_contra hne; exact (hmore a ha hne).1 hu
  · have hall : ∀ g ∈ l, Uses g A ∨ Uses g C → g = a1 ∨ g = c1 := by
      intro g hg hu
      by_contra hne
      push_neg at hne
      have h' := h3 g hg hne.1 hne.2 h12
      rcases hu with hu | hu
      · exact h'.1 hu
      · exact h'.2 hu
    by_cases hac : Uses a1 C
    · left
      have ha1c : ∃ d, (fun t => a1.fn (σ t)) = fun _ => d :=
        two_const hmin hA hC cfg.hAC hau1 hac pk.hA pk.hC
      refine ext5 v hnc hmin hnt hA hC hrk pk ha1 hc1 h12 (hmin.uses_rk ha1 hC hac)
        (userNe c1 hc1 (Or.inr hcu1)).1 (userNe c1 hc1 (Or.inr hcu1)).2 ha1c
        (erU σ pk c1 hc1 (Or.inr hcu1)) ?_
      intro hu
      exact two_const hmin ha1 hC ha1C hu hcu1 ha1c pk.hC
    · have huniq : ∀ a ∈ l, Uses a C → a = c1 := by
        intro a ha hu
        rcases hall a ha (Or.inr hu) with h | h
        · rw [h] at hu; exact absurd hu hac
        · exact h
      have hkill := hNT c1 hc1 hcu1 huniq
      left
      have key : ∃ σ' : (Fin n → Bool) → (Fin (n + 2) → Bool), Pack σ' l A C ∧
          ∃ d, (fun t => c1.fn (σ' t)) = fun _ => d := by
        rcases hkill with ⟨⟨β, hβ⟩, t, c0, hk⟩ | ⟨⟨β, hβ⟩, t, c0, hk⟩
        · obtain ⟨σ', pk', hCv⟩ := mk (!(xor (xor t β) cC))
          refine ⟨σ', pk', c0, funext fun y => ?_⟩
          have h1 : C.fn (σ' y) = xor (!(!(xor (xor t β) cC))) cC := congrFun hCv y
          have h2 : c1.u (σ' y) = t := by
            rw [hβ]; show xor (C.fn (σ' y)) β = t; rw [h1]
            cases t <;> cases β <;> cases cC <;> rfl
          show c1.op (c1.u (σ' y)) (c1.w (σ' y)) = c0
          rw [h2]; exact hk _
        · obtain ⟨σ', pk', hCv⟩ := mk (!(xor (xor t β) cC))
          refine ⟨σ', pk', c0, funext fun y => ?_⟩
          have h1 : C.fn (σ' y) = xor (!(!(xor (xor t β) cC))) cC := congrFun hCv y
          have h2 : c1.w (σ' y) = t := by
            rw [hβ]; show xor (C.fn (σ' y)) β = t; rw [h1]
            cases t <;> cases β <;> cases cC <;> rfl
          show c1.op (c1.u (σ' y)) (c1.w (σ' y)) = c0
          rw [h2]; exact hk _
      obtain ⟨σ', pk', hc1c⟩ := key
      refine ext5 v hnc hmin hnt hA hC hrk pk' hc1 ha1 (Ne.symm h12) hcr1
        (Ne.symm (ne_of_rk_lt har1)) ha1C hc1c (erU σ' pk' a1 ha1 (Or.inl hau1)) ?_
      intro hu
      exact two_const hmin hc1 hA (Ne.symm (ne_of_rk_lt (by omega))) hu hau1 hc1c pk'.hA

/-! ### Rebuilding: two nodes out, two nodes in, all other ranks doubled -/

theorem lit_unique {i j : Fin n} {s : Fn n} (h1 : Lit i s) (h2 : Lit j s) : i = j := by
  obtain ⟨b, hb⟩ := h1
  obtain ⟨b', hb'⟩ := h2
  by_contra hij
  have e0 : xor false b = xor false b' := congrFun (hb.symm.trans hb') (fun _ => false)
  have e1 : xor (Function.update (fun _ => false) i true i) b =
      xor (Function.update (fun _ => false) i true j) b' :=
    congrFun (hb.symm.trans hb') (Function.update (fun _ => false) i true)
  rw [Function.update_apply, Function.update_apply, if_pos rfl, if_neg (Ne.symm hij)] at e1
  revert e0 e1
  cases b <;> cases b' <;> simp

private theorem wm__gh_jkivilin_0f76ee98_5 : True := trivial

theorem Min.nondeg {l : List (Node n)} {f : Fn n} (h : Min l f) {nd : Node n} (hnd : nd ∈ l) :
    ¬ (∀ a b, nd.op a b = nd.op false b) ∧ ¬ (∀ a b, nd.op a b = nd.op a false) := by
  constructor
  · intro hd
    apply h.no_erase hnd
    have e : nd.fn = fun x => nd.op false (nd.w x) := funext fun x => hd _ _
    rw [e]; exact (h.1.2 nd hnd).2.post (nd.op false)
  · intro hd
    apply h.no_erase hnd
    have e : nd.fn = fun x => nd.op (nd.u x) false := funext fun x => hd _ _
    rw [e]; exact (h.1.2 nd hnd).1.post (fun t => nd.op t false)

/-- A reader of `x_p` that cannot be killed through it is `x_p + E`. -/
theorem xor_reader {l : List (Node n)} {f : Fn n} (h : Min l f) {nd : Node n} (hnd : nd ∈ l) {p : Fin n}
    (hR : Reads nd p) (hk : ¬ KillAt nd p) :
    ∃ E c, ((Lit p nd.u ∧ nd.w = E) ∨ (Lit p nd.w ∧ nd.u = E)) ∧
      ∀ x, nd.fn x = xor (xor (x p) (E x)) c := by
  obtain ⟨hd1, hd2⟩ := h.nondeg hnd
  rcases op_cases nd.op with h1 | h1 | ⟨γ, hγ⟩ | ⟨hL, hR'⟩
  · exact absurd h1 hd1
  · exact absurd h1 hd2
  · rcases hR with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine ⟨nd.w, xor b γ, Or.inl ⟨⟨b, hb⟩, rfl⟩, fun x => ?_⟩
      show nd.op (nd.u x) (nd.w x) = _
      rw [hγ, hb]; beta_reduce
      generalize x p = t; generalize nd.w x = s
      cases t <;> cases s <;> cases b <;> cases γ <;> rfl
    · refine ⟨nd.u, xor b γ, Or.inr ⟨⟨b, hb⟩, rfl⟩, fun x => ?_⟩
      show nd.op (nd.u x) (nd.w x) = _
      rw [hγ, hb]; beta_reduce
      generalize x p = t; generalize nd.u x = s
      cases t <;> cases s <;> cases b <;> cases γ <;> rfl
  · exfalso
    rcases hR with hb | hb
    · exact hk (Or.inl ⟨hb, hL⟩)
    · exact hk (Or.inr ⟨hb, hR'⟩)

/-- A user of `C` that `C` cannot kill is `C + e`. -/
theorem xor_user {l : List (Node n)} {f : Fn n} (h : Min l f) {H C : Node n} (hH : H ∈ l)
    (hu : Uses H C) (hk : ¬ KillBy H C) :
    ∃ e c, ((Twin C.fn H.u ∧ H.w = e) ∨ (Twin C.fn H.w ∧ H.u = e)) ∧
      ∀ x, H.fn x = xor (xor (C.fn x) (e x)) c := by
  obtain ⟨hd1, hd2⟩ := h.nondeg hH
  rcases op_cases H.op with h1 | h1 | ⟨γ, hγ⟩ | ⟨hL, hR'⟩
  · exact absurd h1 hd1
  · exact absurd h1 hd2
  · rcases hu with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine ⟨H.w, xor b γ, Or.inl ⟨⟨b, hb⟩, rfl⟩, fun x => ?_⟩
      show H.op (H.u x) (H.w x) = _
      rw [hγ, hb]; beta_reduce
      generalize C.fn x = t; generalize H.w x = s
      cases t <;> cases s <;> cases b <;> cases γ <;> rfl
    · refine ⟨H.u, xor b γ, Or.inr ⟨⟨b, hb⟩, rfl⟩, fun x => ?_⟩
-- github.com/jkivilin/pequalnp-related-findings · counting-mod-3/lean/Mod3.lean · wm__gh_jkivilin_0f76ee98_6
      show H.op (H.u x) (H.w x) = _
      rw [hγ, hb]; beta_reduce
      generalize C.fn x = t; generalize H.u x = s
      cases t <;> cases s <;> cases b <;> cases γ <;> rfl
  · exfalso
    rcases hu with hb | hb
    · exact hk (Or.inl ⟨hb, hL⟩)
    · exact hk (Or.inr ⟨hb, hR'⟩)

private theorem wm__gh_jkivilin_0f76ee98_6 : True := trivial

def dbl (nd : Node n) : Node n := ⟨nd.op, nd.u, nd.w, 2 * nd.rk⟩

noncomputable def surg (l : List (Node n)) (a b n1 n2 : Node n) : List (Node n) :=
  n1 :: n2 :: ((l.erase a).erase b).map dbl

theorem surg_len {l : List (Node n)} {a b : Node n} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (n1 n2 : Node n) : (surg l a b n1 n2).length = l.length := by
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
  have h1 := List.length_erase_of_mem ha
  have h2 := List.length_erase_of_mem hb'
  have h3 := List.length_pos_of_mem ha
  have h4 := List.length_pos_of_mem hb'
  simp only [surg, List.length_cons, List.length_map]
  omega

theorem mem_surg_old {l : List (Node n)} {a b n1 n2 nd : Node n} (hnd : nd ∈ l) (h1 : nd ≠ a)
    (h2 : nd ≠ b) : dbl nd ∈ surg l a b n1 n2 := by
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨nd, ?_, rfl⟩))
  exact (List.mem_erase_of_ne h2).2 ((List.mem_erase_of_ne h1).2 hnd)

theorem surg_cases {l : List (Node n)} (hl : Net l) {a b n1 n2 x : Node n}
    (hx : x ∈ surg l a b n1 n2) : x = n1 ∨ x = n2 ∨ ∃ nd ∈ l, nd ≠ a ∧ nd ≠ b ∧ x = dbl nd := by
  have hnd : l.Nodup := List.Nodup.of_map _ hl.1
  rcases List.mem_cons.1 hx with h | h
  · exact Or.inl h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inr (Or.inl h)
  obtain ⟨nd, hnd', rfl⟩ := List.mem_map.1 h
  have h1 := ((hnd.erase a).mem_erase_iff).1 hnd'
  have h2 := (hnd.mem_erase_iff).1 h1.2
  exact Or.inr (Or.inr ⟨nd, h2.2, h2.1, h1.1, rfl⟩)

theorem surg_transfer {l : List (Node n)} (a b n1 n2 : Node n) {r : ℕ} {g : Fn n} (h : Avail l r g)
    (hrep : ∀ x, x = a ∨ x = b → x ∈ l → x.rk < r → Twin x.fn g →
      Avail (surg l a b n1 n2) (2 * r) g) : Avail (surg l a b n1 n2) (2 * r) g := by
  rcases h with h | ⟨x, hx, hxr, hxt⟩
  · exact Or.inl h
  · by_cases hxa : x = a ∨ x = b
    · exact hrep x hxa hx hxr hxt
    · push_neg at hxa
      exact Or.inr ⟨dbl x, mem_surg_old hx hxa.1 hxa.2, by show 2 * x.rk < 2 * r; omega, hxt⟩

theorem surg_net {l : List (Node n)} (hl : Net l) (a b n1 n2 : Node n) (hr12 : n1.rk ≠ n2.rk)
    (hr : ∀ nd ∈ l, nd ≠ a → nd ≠ b → 2 * nd.rk ≠ n1.rk ∧ 2 * nd.rk ≠ n2.rk)
    (h1 : Avail (surg l a b n1 n2) n1.rk n1.u ∧ Avail (surg l a b n1 n2) n1.rk n1.w)
    (h2 : Avail (surg l a b n1 n2) n2.rk n2.u ∧ Avail (surg l a b n1 n2) n2.rk n2.w)
    (hk : ∀ nd ∈ l, nd ≠ a → nd ≠ b → Avail (surg l a b n1 n2) (2 * nd.rk) nd.u ∧
      Avail (surg l a b n1 n2) (2 * nd.rk) nd.w) : Net (surg l a b n1 n2) := by
  have hnd : l.Nodup := List.Nodup.of_map _ hl.1
  refine ⟨?_, ?_⟩
  · have hrest : (((l.erase a).erase b).map dbl).map Node.rk =
        (((l.erase a).erase b).map Node.rk).map (fun r => 2 * r) := by
      rw [List.map_map, List.map_map]; rfl
    have hsub : (((l.erase a).erase b).map Node.rk).Nodup :=
      hl.1.sublist (((List.erase_sublist).trans (List.erase_sublist)).map _)
    have hmem : ∀ r, r ∈ (((l.erase a).erase b).map dbl).map Node.rk →
        ∃ nd ∈ l, nd ≠ a ∧ nd ≠ b ∧ r = 2 * nd.rk := by
      intro r hr'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr'
      obtain ⟨nd, hnd', rfl⟩ := List.mem_map.1 hx
      have h1 := ((hnd.erase a).mem_erase_iff).1 hnd'
      have h2 := (hnd.mem_erase_iff).1 h1.2
      exact ⟨nd, h2.2, h2.1, h1.1, rfl⟩
    show (n1.rk :: n2.rk :: (((l.erase a).erase b).map dbl).map Node.rk).Nodup
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, ?_⟩⟩
    · intro hm
      rcases List.mem_cons.1 hm with h | h
      · exact hr12 h
      · obtain ⟨nd, h3, h4, h5, h6⟩ := hmem _ h
        exact (hr nd h3 h4 h5).1 h6.symm
    · intro hm
      obtain ⟨nd, h3, h4, h5, h6⟩ := hmem _ hm
      exact (hr nd h3 h4 h5).2 h6.symm
    · rw [hrest]
      exact hsub.map (fun x y h => by omega)
  · intro x hx
    rcases surg_cases hl hx with rfl | rfl | ⟨nd, h3, h4, h5, rfl⟩
    · exact h1
    · exact h2
    · exact hk nd h3 h4 h5

theorem countP_surg {l : List (Node n)} {a b : Node n} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (n1 n2 : Node n) (q : Node n → Bool) :
    (surg l a b n1 n2).countP q + ((if q (dbl a) = true then 1 else 0) + (if q (dbl b) = true then 1 else 0))
      = (if q n1 = true then 1 else 0) + (if q n2 = true then 1 else 0) + l.countP (q ∘ dbl) := by
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
  have e1 := (List.perm_cons_erase ha).countP_eq (q ∘ dbl)
  have e2 := (List.perm_cons_erase hb').countP_eq (q ∘ dbl)
  rw [List.countP_cons] at e1 e2
  unfold surg
  rw [List.countP_cons, List.countP_cons, List.countP_map]
  simp only [Function.comp] at e1 e2 ⊢
  omega

open Classical in
noncomputable def lv (s : Fn n) : ℕ := if ∃ p, Lit p s then 1 else 0

theorem lv_lit {p : Fin n} {s : Fn n} (h : Lit p s) : lv s = 1 := by
  unfold lv; rw [if_pos ⟨p, h⟩]

theorem lv_not {s : Fn n} (h : ∀ p, ¬ Lit p s) : lv s = 0 := by
  unfold lv; rw [if_neg (fun ⟨p, hp⟩ => h p hp)]

/-- The number of literal sources of a node. -/
noncomputable def ve1 (nd : Node n) : ℕ := lv nd.u + lv nd.w

noncomputable def ve (l : List (Node n)) : ℕ := (l.map ve1).sum

theorem ve_surg {l : List (Node n)} {a b : Node n} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (n1 n2 : Node n) : ve (surg l a b n1 n2) + (ve1 a + ve1 b) = ve1 n1 + ve1 n2 + ve l := by
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
  have e1 := ((List.perm_cons_erase ha).map ve1).sum_eq
  have e2 := ((List.perm_cons_erase hb').map ve1).sum_eq
  have e3 : (((l.erase a).erase b).map dbl).map ve1 = ((l.erase a).erase b).map ve1 := by
    rw [List.map_map]; rfl
  simp only [List.map_cons, List.sum_cons] at e1 e2
  unfold ve surg
  simp only [List.map_cons, List.sum_cons, e3]
  omega

theorem surg_min {l : List (Node n)} {f : Fn n} (h : Min l f) {l' : List (Node n)} (hn : Net l')
    (hc : Computes l' f) (hlen : l'.length = l.length) : Min l' f :=
  ⟨hn, hc, fun l'' h1 h2 => by rw [hlen]; exact h.2.2 l'' h1 h2⟩

/-! ### The chain step: `C = x_j + E` with the only user `H = C + e2` becomes `x_j + (E + e2)` -/

theorem upd_i (z : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) (a c : Bool) : upd z i j a c i = a := by
  simp [upd, Function.update_apply, hij]

theorem upd_j (z : Fin n → Bool) (i j : Fin n) (a c : Bool) : upd z i j a c j = c := by
  simp [upd]

theorem upd_o (z : Fin n → Bool) {i j q : Fin n} (hqi : q ≠ i) (hqj : q ≠ j) (a c a' c' : Bool) :
    upd z i j a c q = upd z i j a' c' q := by
  simp [upd, Function.update_apply, hqi, hqj]

/-- The number of nodes of rank above `r`. -/
def ab (l : List (Node n)) (r : ℕ) : ℕ := l.countP (fun nd => decide (r < nd.rk))

theorem ab_surg {l : List (Node n)} {a b : Node n} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (n1 n2 : Node n) (θ : ℕ) :
    ab (surg l a b n1 n2) θ + ((if θ < 2 * a.rk then 1 else 0) + (if θ < 2 * b.rk then 1 else 0)) =
      (if θ < n1.rk then 1 else 0) + (if θ < n2.rk then 1 else 0) +
        l.countP (fun nd => decide (θ < 2 * nd.rk)) := by
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
  have hp : ((fun nd : Node n => decide (θ < nd.rk)) ∘ dbl) = fun nd => decide (θ < 2 * nd.rk) := rfl
  have e1 := (List.perm_cons_erase ha).countP_eq (fun nd : Node n => decide (θ < 2 * nd.rk))
  have e2 := (List.perm_cons_erase hb').countP_eq (fun nd : Node n => decide (θ < 2 * nd.rk))
  rw [List.countP_cons] at e1 e2
  unfold ab surg
  rw [List.countP_cons, List.countP_cons, List.countP_map, hp]
  simp only [decide_eq_true_eq] at e1 e2 ⊢
  omega

theorem ab_dbl (l : List (Node n)) (r : ℕ) : l.countP (fun nd => decide (2 * r < 2 * nd.rk)) = ab l r := by
  unfold ab
  apply List.countP_congr
  intro x _
  rw [decide_eq_true_eq, decide_eq_true_eq]; omega

theorem ab_dbl' (l : List (Node n)) (r : ℕ) :
    l.countP (fun nd => decide (2 * r + 1 < 2 * nd.rk)) = ab l r := by
  unfold ab
  apply List.countP_congr
  intro x _
  rw [decide_eq_true_eq, decide_eq_true_eq]; omega

def chE (E e2 : Fn n) (r : ℕ) : Node n := ⟨fun a b => xor a b, E, e2, 2 * r⟩

def chC (j : Fin n) (E e2 : Fn n) (c : Bool) (r : ℕ) : Node n :=
  ⟨fun a b => xor (xor a b) c, fun x => x j, (chE E e2 r).fn, 2 * r + 1⟩

noncomputable abbrev chL (l : List (Node n)) (C H : Node n) (j : Fin n) (E e2 : Fn n) (c : Bool) :
    List (Node n) :=
  surg l C H (chE E e2 H.rk) (chC j E e2 c H.rk)

theorem chain_step {l : List (Node n)} {f : Fn n} (hmin : Min l f) (hnt : ¬ Triv f) {i j : Fin n}
    {A C : Node n} {E : Fn n} {cA cC : Bool} (cfg : Cfg l i j A C E cA cC)
    (hSep : ∃ z, f (upd z i j false false) ≠ f (upd z i j true true))
    (hRi2 : ∀ nd ∈ l, ∀ nd' ∈ l, Reads nd i → Reads nd' i → nd = A ∨ nd' = A ∨ nd = nd')
    (hCout : ¬ Twin C.fn f) {H : Node n} (hH : H ∈ l) (hHu : Uses H C)
    (huniq : ∀ a ∈ l, Uses a C → a = H) (hk : ¬ KillBy H C) :
    ∃ (l' : List (Node n)) (C' : Node n) (E' : Fn n) (c' : Bool),
      Min l' f ∧ l'.length = l.length ∧ ve l' = ve l ∧
      dbl A ∈ l' ∧ C' ∈ l' ∧ C'.rk = 2 * H.rk + 1 ∧ (∀ x ∈ l', (dbl A).rk ≤ x.rk) ∧
      (Lit j C'.u ∧ C'.w = E') ∧ (∀ x, C'.fn x = xor (xor (x j) (E' x)) c') ∧
      (∀ x ∈ l', Reads x j → x = dbl A ∨ x = C') ∧
      (∀ x ∈ l', Reads x i → ∃ nd ∈ l, Reads nd i ∧ x = dbl nd) ∧
      ab l' (2 * H.rk + 1) = ab l H.rk ∧
      (∀ r, ab l' (2 * r) + (if r < C.rk then 1 else 0) = (if r ≤ H.rk then 1 else 0) + ab l r) ∧
      C.rk < H.rk ∧ ¬ Reads H i ∧ ∀ nd ∈ l, nd ≠ C → nd ≠ H → dbl nd ∈ l' := by
  have hl := hmin.1
  obtain ⟨hE, hEj, hEi, hEA⟩ := cfg.hE hmin
  have hrkAC := cfg.rkAC hmin
  have hA := cfg.hA
  have hC := cfg.hC
  have hij := cfg.hij
  have hrk : C.rk < H.rk := hmin.uses_rk hH hC hHu
  have hCH : C ≠ H := ne_of_rk_lt hrk
  have hAH : A ≠ H := ne_of_rk_lt (by omega)
  obtain ⟨e2, c2, hHsrc, hHfn⟩ := xor_user hmin hH hHu hk
  have hntC : ¬ Triv C.fn := fun h => hmin.no_erase hC (Or.inl h)
  have hntH : ¬ Triv H.fn := fun h => hmin.no_erase hH (Or.inl h)
  have he2 : Avail l H.rk e2 := by
    rcases hHsrc with ⟨-, h⟩ | ⟨-, h⟩
    · rw [← h]; exact (hl.2 H hH).2
    · rw [← h]; exact (hl.2 H hH).1
  have hnCE : ¬ Twin C.fn E := fun ht => hmin.no_erase hC (hE.twin ht.symm)
  have hnCe2 : ¬ Twin C.fn e2 := by
    rintro ⟨b, hb⟩
    apply hntH
    refine Or.inl ⟨xor b c2, funext fun x => ?_⟩
    rw [hHfn, hb]; beta_reduce
    generalize C.fn x = t
    cases t <;> cases b <;> cases c2 <;> rfl
  have hRH : ∀ p, Lit p e2 → Reads H p := by
    intro p hp
    rcases hHsrc with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr (by rw [h]; exact hp)
    · exact Or.inl (by rw [h]; exact hp)
  have he2j : ¬ Lit j e2 := by
    intro hp
    rcases cfg.hRj H hH (hRH j hp) with h | h
    · exact hAH h.symm
    · exact hCH h.symm
  have he2i : ¬ Lit i e2 := by
    rintro ⟨b, hb⟩
    have hRHi : Reads H i := hRH i ⟨b, hb⟩
    have inv : ∀ r, ∀ nd ∈ l, nd.rk = r → nd ≠ C → ∀ z : Fin n → Bool,
        nd.fn (upd z i j false false) = nd.fn (upd z i j true true) := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro nd hnd hr hndC z
        have hs : ∀ (rr : ℕ), rr ≤ nd.rk → ∀ s : Fn n, Avail l rr s →
            (∀ p, Lit p s → p ≠ i ∧ p ≠ j) → ¬ Twin C.fn s →
            s (upd z i j false false) = s (upd z i j true true) := by
          rintro rr hrr s ((⟨c, rfl⟩ | ⟨p, c, rfl⟩) | ⟨a, ha, har, c, rfl⟩) hlit hnt'
          · rfl
          · obtain ⟨h1, h2⟩ := hlit p ⟨c, rfl⟩
            show xor (upd z i j false false p) c = xor (upd z i j true true p) c
-- github.com/jkivilin/pequalnp-related-findings · counting-mod-3/lean/Mod3.lean · wm__gh_jkivilin_0f76ee98_7
            rw [upd_o z h1 h2 false false true true]
          · have haC : a ≠ C := fun h => hnt' ⟨c, by rw [h]⟩
            show xor (a.fn _) c = xor (a.fn _) c
            rw [ih a.rk (by omega) a ha rfl haC z]
        by_cases hndA : nd = A
        · rw [hndA, cfg.hAfn, cfg.hAfn, upd_i z hij, upd_j, upd_i z hij, upd_j]; rfl
        by_cases hndH : nd = H
        · have hEz := hs C.rk (by rw [hndH]; omega) E hE
            (fun p hp => ⟨fun h => hEi (h ▸ hp), fun h => hEj (h ▸ hp)⟩) hnCE
          rw [hndH, hHfn, hHfn, cfg.hCfn, cfg.hCfn, hb]; beta_reduce
          rw [upd_i z hij, upd_j, upd_i z hij, upd_j, hEz]
          generalize E _ = t
          cases t <;> cases b <;> cases cC <;> cases c2 <;> rfl
        have hlit : ∀ p, Reads nd p → p ≠ i ∧ p ≠ j := by
          intro p hR
          constructor
          · rintro rfl
            rcases hRi2 nd hnd H hH hR hRHi with h | h | h
            · exact hndA h
            · exact hAH h.symm
            · exact hndH h
          · rintro rfl
            rcases cfg.hRj nd hnd hR with h | h
            · exact hndA h
            · exact hndC h
        show nd.op (nd.u _) (nd.w _) = nd.op (nd.u _) (nd.w _)
        rw [hs nd.rk le_rfl nd.u (hl.2 nd hnd).1 (fun p hp => hlit p (Or.inl hp))
            (fun ht => hndH (huniq nd hnd (Or.inl ht))),
          hs nd.rk le_rfl nd.w (hl.2 nd hnd).2 (fun p hp => hlit p (Or.inr hp))
            (fun ht => hndH (huniq nd hnd (Or.inr ht)))]
    obtain ⟨z, hz⟩ := hSep
    apply hz
    obtain ⟨r, hr⟩ := hmin.2.1
    rcases hr with h | ⟨a, ha, -, c, hc⟩
    · exact absurd h hnt
    · have haC : a ≠ C := fun h => hCout ⟨c, by rw [← h]; exact hc⟩
      rw [hc]; show xor (a.fn _) c = xor (a.fn _) c
      rw [inv a.rk a ha rfl haC z]
  have hfn : (chC j E e2 (xor cC c2) H.rk).fn = H.fn := by
    funext x
    show xor (xor (x j) (xor (E x) (e2 x))) (xor cC c2) = H.fn x
    rw [hHfn, cfg.hCfn]
    generalize x j = t; generalize E x = s; generalize e2 x = w
    cases t <;> cases s <;> cases w <;> cases cC <;> cases c2 <;> rfl
  have hmemE : chE E e2 H.rk ∈ chL l C H j E e2 (xor cC c2) := List.mem_cons_self
  have hmemC : chC j E e2 (xor cC c2) H.rk ∈ chL l C H j E e2 (xor cC c2) :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have T : ∀ r g, Avail l r g → ¬ Twin C.fn g → Avail (chL l C H j E e2 (xor cC c2)) (2 * r) g := by
    intro r g hg hng
    apply surg_transfer _ _ _ _ hg
    intro x hx' hx hxr hxt
    rcases hx' with h | h
    · rw [h] at hxt; exact absurd hxt hng
    · rw [h] at hxr hxt
      exact Or.inr ⟨_, hmemC, by show 2 * H.rk + 1 < 2 * r; omega, by rw [hfn]; exact hxt⟩
  have hnet : Net (chL l C H j E e2 (xor cC c2)) := by
    apply surg_net hl C H _ _ (by show 2 * H.rk ≠ 2 * H.rk + 1; omega)
    · intro nd hnd h1 h2
      have : nd.rk ≠ H.rk := fun h => h2 (rk_inj hl hnd hH h)
      constructor
      · show 2 * nd.rk ≠ 2 * H.rk; omega
      · show 2 * nd.rk ≠ 2 * H.rk + 1; omega
    · exact ⟨(T C.rk E hE hnCE).mono (fun a h => h) (by show 2 * C.rk ≤ 2 * H.rk; omega),
        T H.rk e2 he2 hnCe2⟩
    · exact ⟨Or.inl (Or.inr ⟨j, false, by funext x; simp [chC]⟩),
        Or.inr ⟨_, hmemE, by show 2 * H.rk < 2 * H.rk + 1; omega, Twin.refl _⟩⟩
    · intro nd hnd h1 h2
      exact ⟨T _ _ (hl.2 nd hnd).1 (fun ht => h2 (huniq nd hnd (Or.inl ht))),
        T _ _ (hl.2 nd hnd).2 (fun ht => h2 (huniq nd hnd (Or.inr ht)))⟩
  have hcomp : Computes (chL l C H j E e2 (xor cC c2)) f := by
    obtain ⟨r, hr⟩ := hmin.2.1
    exact ⟨2 * r, T r f hr hCout⟩
  have hlen : (chL l C H j E e2 (xor cC c2)).length = l.length := surg_len hC hH hCH _ _
  have hmin' := surg_min hmin hnet hcomp hlen
  have hEnT : ¬ Triv (chE E e2 H.rk).fn := fun h => hmin'.no_erase hmemE (Or.inl h)
  have hve : ve (chL l C H j E e2 (xor cC c2)) = ve l := by
    have hv := ve_surg hC hH hCH (chE E e2 H.rk) (chC j E e2 (xor cC c2) H.rk)
    have hvC : ve1 C = 1 + lv E := by
      unfold ve1
      rcases cfg.hCsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [lv_lit h1, h2]
      · rw [lv_lit h1, h2]; omega
    have hnl : ∀ s : Fn n, Twin C.fn s → lv s = 0 := by
      intro s ht
      apply lv_not
      rintro p ⟨b, hb⟩
      exact hntC (Triv.twin (Or.inr ⟨p, b, hb⟩) ht.symm)
    have hvH : ve1 H = lv e2 := by
      unfold ve1
      rcases hHsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hnl _ h1, h2]; omega
      · rw [hnl _ h1, h2]; omega
    have hvE : ve1 (chE E e2 H.rk) = lv E + lv e2 := rfl
    have hvC' : ve1 (chC j E e2 (xor cC c2) H.rk) = 1 := by
      show lv (fun x => x j) + lv (chE E e2 H.rk).fn = 1
      rw [lv_lit (p := j) ⟨false, by funext x; simp⟩,
        lv_not (fun p hp => hEnT (by obtain ⟨b, hb⟩ := hp; exact Or.inr ⟨p, b, hb⟩))]
    show ve (surg l C H (chE E e2 H.rk) (chC j E e2 (xor cC c2) H.rk)) = ve l
    omega
  refine ⟨chL l C H j E e2 (xor cC c2), chC j E e2 (xor cC c2) H.rk, (chE E e2 H.rk).fn, xor cC c2,
    hmin', hlen, hve, mem_surg_old hA cfg.hAC hAH, hmemC, rfl, ?_, ⟨⟨false, by funext x; simp [chC]⟩, rfl⟩,
    fun x => rfl, ?_, ?_, ?_, ?_, hrk, ?_, fun nd hnd h1 h2 => mem_surg_old hnd h1 h2⟩
  · intro x hx
    have hAm := cfg.hAmin
    rcases surg_cases hl hx with rfl | rfl | ⟨nd, h3, -, -, rfl⟩
    · have := hAm H hH; show 2 * A.rk ≤ 2 * H.rk; omega
    · have := hAm H hH; show 2 * A.rk ≤ 2 * H.rk + 1; omega
    · have := hAm nd h3; show 2 * A.rk ≤ 2 * nd.rk; omega
  · intro x hx hR
    rcases surg_cases hl hx with rfl | rfl | ⟨nd, h3, h4, h5, rfl⟩
    · rcases hR with h | h
      · exact absurd h hEj
      · exact absurd h he2j
    · exact Or.inr rfl
    · rcases cfg.hRj nd h3 hR with h | h
      · exact Or.inl (by rw [h])
      · exact absurd h h4
  · intro x hx hR
    rcases surg_cases hl hx with rfl | rfl | ⟨nd, h3, h4, h5, rfl⟩
    · rcases hR with h | h
      · exact absurd h hEi
      · exact absurd h he2i
    · exfalso
      rcases hR with h | h
      · exact hij (lit_unique h ⟨false, by funext x; simp [chC]⟩)
      · obtain ⟨b, hb⟩ := h
        exact hEnT (Or.inr ⟨i, b, hb⟩)
    · exact ⟨nd, h3, hR, rfl⟩
  · have h := ab_surg hC hH hCH (chE E e2 H.rk) (chC j E e2 (xor cC c2) H.rk) (2 * H.rk + 1)
    rw [ab_dbl'] at h
    have e1 : (chE E e2 H.rk).rk = 2 * H.rk := rfl
    have e2' : (chC j E e2 (xor cC c2) H.rk).rk = 2 * H.rk + 1 := rfl
    rw [e1, e2'] at h
    show ab (surg l C H (chE E e2 H.rk) (chC j E e2 (xor cC c2) H.rk)) (2 * H.rk + 1) = ab l H.rk
    split_ifs at h <;> omega
  · intro r
    have h := ab_surg hC hH hCH (chE E e2 H.rk) (chC j E e2 (xor cC c2) H.rk) (2 * r)
    rw [ab_dbl] at h
    have e1 : (chE E e2 H.rk).rk = 2 * H.rk := rfl
    have e2' : (chC j E e2 (xor cC c2) H.rk).rk = 2 * H.rk + 1 := rfl
    rw [e1, e2'] at h
    show ab (surg l C H (chE E e2 H.rk) (chC j E e2 (xor cC c2) H.rk)) (2 * r) + _ = _
    split_ifs at h ⊢ <;> omega
  · have hnl : ∀ s : Fn n, Twin C.fn s → ¬ Lit i s := by
      rintro s ht ⟨b, hb⟩
      exact hntC (Triv.twin (Or.inr ⟨i, b, hb⟩) ht.symm)
    rintro (h | h)
    · rcases hHsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnl _ h1 h
      · rw [h2] at h; exact he2i h
    · rcases hHsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at h; exact he2i h
      · exact hnl _ h1 h

/-! ### Case 3: `A` and `C` have one common user `G` and no other -/

theorem and_form (op : Bool → Bool → Bool) (h1 : ¬ ∀ a b, op a b = op false b)
    (h2 : ¬ ∀ a b, op a b = op a false)
    (hk : (∃ t c, ∀ s, op t s = c) ∨ (∃ t c, ∀ s, op s t = c)) :
    ∃ α β γ, ∀ a b, op a b = xor ((xor a α) && (xor b β)) γ := by
  revert h1 h2 hk
  obtain ⟨p, hp⟩ : ∃ p, op false false = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, op false true = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, op true false = r := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, op true true = s := ⟨_, rfl⟩
  have h : ∀ a b, op a b = if a then (if b then s else r) else (if b then q else p) := by
    intro a b; cases a <;> cases b <;> simp [*]
  simp only [h]
  clear h hp hq hr hs
  revert p q r s
  decide

private theorem wm__gh_jkivilin_0f76ee98_7 : True := trivial

theorem not_out (v : ℕ → Bool) (hnc : ¬ ∃ d, (fun y : Fin n → Bool => v (cnt y + 1)) = fun _ => d)
    {l : List (Node (n + 2))} (hmin : Min l (fun x => v (cnt x))) {i j : Fin (n + 2)}
    {A C : Node (n + 2)} {E : Fn (n + 2)} {cA cC : Bool} (cfg : Cfg l i j A C E cA cC) :
    ¬ Twin A.fn (fun x => v (cnt x)) ∧ ¬ Twin C.fn (fun x => v (cnt x)) := by
  obtain ⟨σ, -, h2, h3, h4⟩ := e2 hmin cfg false
  have out : ∀ M : Node (n + 2), (∃ d, (fun t => M.fn (σ t)) = fun _ => d) →
      ¬ Twin M.fn (fun x => v (cnt x)) := by
    intro M hM ht
    obtain ⟨d, hd⟩ := twin_const ht hM
    apply hnc
    refine ⟨d, funext fun t => ?_⟩
    have := congrFun hd t
    simp only [h4] at this
    exact this
  exact ⟨out A ⟨_, h2⟩, out C ⟨_, h3⟩⟩

def c3A (i : Fin n) (E : Fn n) (r : ℕ) : Node n := ⟨fun a b => xor a b, fun x => x i, E, 2 * r + 1⟩

def c3G (α β γ : Bool) (A' C : Fn n) (r : ℕ) : Node n :=
  ⟨fun a b => xor ((xor a α) && (xor b β)) γ, A', C, 2 * r⟩

theorem case3 {l : List (Node n)} {f : Fn n} (hmin : Min l f) (hnt : ¬ Triv f) {i j : Fin n}
    {A C : Node n} {E : Fn n} {cA cC : Bool} (cfg : Cfg l i j A C E cA cC) (hAout : ¬ Twin A.fn f)
    (hCout : ¬ Twin C.fn f) {G : Node n} (hG : G ∈ l) (hGA : Uses G A) (hGC : Uses G C)
    (hAu : ∀ a ∈ l, Uses a A → a = G) (hCu : ∀ a ∈ l, Uses a C → a = G) (hkill : KillBy G C)
    (hD : ∀ m : Fin n, m ≠ i → m ≠ j → ∀ a c : Bool, ∃ x : Fin n → Bool, x i = a ∧ x m = c ∧
      f x ≠ f (Function.update x j (!(x j)))) :
    ∃ l', Min l' f ∧ l'.length = l.length ∧ ve l' < ve l := by
  have hl := hmin.1
  obtain ⟨hE, hEj, hEi, hEA⟩ := cfg.hE hmin
  have hrkAC := cfg.rkAC hmin
  have hA := cfg.hA
  have hC := cfg.hC
  have hij := cfg.hij
  have hrkG : C.rk < G.rk := hmin.uses_rk hG hC hGC
  have hntA : ¬ Triv A.fn := fun h => hmin.no_erase hA (Or.inl h)
  have hntC : ¬ Triv C.fn := fun h => hmin.no_erase hC (Or.inl h)
  have hAG : A ≠ G := ne_of_rk_lt (by omega)
  have hCG : C ≠ G := ne_of_rk_lt hrkG
  obtain ⟨α, β, γ, hGf⟩ : ∃ α β γ, ∀ x, G.fn x = xor ((xor (A.fn x) α) && (xor (C.fn x) β)) γ := by
    obtain ⟨hd1, hd2⟩ := hmin.nondeg hG
    have hk' : (∃ t c, ∀ s, G.op t s = c) ∨ (∃ t c, ∀ s, G.op s t = c) := by
      rcases hkill with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨α, β, γ, hop⟩ := and_form G.op hd1 hd2 hk'
    rcases hGA with ⟨a', ha'⟩ | ⟨a', ha'⟩ <;> rcases hGC with ⟨b', hb'⟩ | ⟨b', hb'⟩
    · exact absurd (hmin.twin_eq hA hC (Twin.trans ⟨a', ha'⟩ (Twin.symm ⟨b', hb'⟩))) cfg.hAC
    · refine ⟨xor a' α, xor b' β, γ, fun x => ?_⟩
      show G.op (G.u x) (G.w x) = _
      rw [hop, ha', hb']; beta_reduce
      generalize A.fn x = t; generalize C.fn x = s
      cases t <;> cases s <;> cases a' <;> cases b' <;> cases α <;> cases β <;> cases γ <;> rfl
    · refine ⟨xor a' β, xor b' α, γ, fun x => ?_⟩
      show G.op (G.u x) (G.w x) = _
      rw [hop, ha', hb']; beta_reduce
      generalize A.fn x = t; generalize C.fn x = s
      cases t <;> cases s <;> cases a' <;> cases b' <;> cases α <;> cases β <;> cases γ <;> rfl
    · exact absurd (hmin.twin_eq hA hC (Twin.trans ⟨a', ha'⟩ (Twin.symm ⟨b', hb'⟩))) cfg.hAC
  rcases hE with (⟨c, hc⟩ | ⟨m, b, hm⟩) | ⟨N, hN, hNr, hNt⟩
  · exfalso
    apply hntC
    refine Or.inr ⟨j, xor c cC, funext fun x => ?_⟩
    rw [cfg.hCfn, hc]
    generalize x j = t
    cases t <;> cases c <;> cases cC <;> rfl
  · -- the other source of `C` is an input: impossible
    exfalso
    have hmi : m ≠ i := fun h => hEi ⟨b, h ▸ hm⟩
    have hmj : m ≠ j := fun h => hEj ⟨b, h ▸ hm⟩
    obtain ⟨x, hxi, hxm, hx⟩ := hD m hmi hmj false (xor (xor (xor (xor (xor cA α) b) cC) β) true)
    apply hx
    have hj' : Function.update x j (!(x j)) j = !(x j) := by simp
    have ho : ∀ q, q ≠ j → Function.update x j (!(x j)) q = x q := by
      intro q hq; simp [Function.update_apply, hq]
    have inv : ∀ r, ∀ nd ∈ l, nd.rk = r → nd ≠ A → nd ≠ C →
        nd.fn x = nd.fn (Function.update x j (!(x j))) := by
      intro r
-- github.com/jkivilin/pequalnp-related-findings · counting-mod-3/lean/Mod3.lean · wm__gh_jkivilin_0f76ee98_8
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro nd hnd hr hnA hnC
        by_cases hnG : nd = G
        · rw [hnG, hGf, hGf, cfg.hAfn, cfg.hAfn, cfg.hCfn, cfg.hCfn, hm]; beta_reduce
          rw [hj', ho i hij, ho m hmj, hxi, hxm]
          generalize x j = t
          cases t <;> cases cA <;> cases α <;> cases b <;> cases cC <;> cases β <;> cases γ <;> rfl
        have hs : ∀ s : Fn n, Avail l nd.rk s → (∀ p, Lit p s → p ≠ j) → ¬ Twin A.fn s →
            ¬ Twin C.fn s → s x = s (Function.update x j (!(x j))) := by
          rintro s ((⟨c, rfl⟩ | ⟨p, c, rfl⟩) | ⟨a, ha, har, c, rfl⟩) hlit h1 h2
          · rfl
          · show xor (x p) c = xor (Function.update x j (!(x j)) p) c
            rw [ho p (hlit p ⟨c, rfl⟩)]
          · show xor (a.fn x) c = xor (a.fn _) c
            rw [ih a.rk (by omega) a ha rfl (fun h => h1 ⟨c, by rw [h]⟩) (fun h => h2 ⟨c, by rw [h]⟩)]
        have hlit : ∀ p, Reads nd p → p ≠ j := by
          rintro p hR rfl
          rcases cfg.hRj nd hnd hR with h | h
          · exact hnA h
          · exact hnC h
        show nd.op (nd.u x) (nd.w x) = nd.op (nd.u _) (nd.w _)
        rw [← hs nd.u (hl.2 nd hnd).1 (fun p hp => hlit p (Or.inl hp))
            (fun ht => hnG (hAu nd hnd (Or.inl ht))) (fun ht => hnG (hCu nd hnd (Or.inl ht))),
          ← hs nd.w (hl.2 nd hnd).2 (fun p hp => hlit p (Or.inr hp))
            (fun ht => hnG (hAu nd hnd (Or.inr ht))) (fun ht => hnG (hCu nd hnd (Or.inr ht)))]
    obtain ⟨r, hr⟩ := hmin.2.1
    rcases hr with h | ⟨a, ha, -, c, hc⟩
    · exact absurd h hnt
    · have haA : a ≠ A := fun h => hAout ⟨c, by rw [← h]; exact hc⟩
      have haC : a ≠ C := fun h => hCout ⟨c, by rw [← h]; exact hc⟩
      rw [hc]; show xor (a.fn x) c = xor (a.fn _) c
      rw [inv a.rk a ha rfl haA haC]
  · -- the other source of `C` is a gate: `A` becomes `x_i + E`
    have hET : ¬ Triv E := fun h => hmin.no_erase hN (Or.inl (h.twin hNt.symm))
    obtain ⟨α', hα'⟩ : ∃ α' : Bool, α' = xor (xor (xor (xor α β) cA) cC) true := ⟨_, rfl⟩
    have hfn : (c3G α' β γ (c3A i E C.rk).fn C.fn G.rk).fn = G.fn := by
      funext x
      show xor ((xor (xor (x i) (E x)) α') && (xor (C.fn x) β)) γ = G.fn x
      rw [hGf, cfg.hAfn, cfg.hCfn, hα']
      generalize x i = t; generalize x j = s; generalize E x = w
      cases t <;> cases s <;> cases w <;> cases α <;> cases β <;> cases γ <;> cases cA <;> cases cC <;> rfl
    have hmemA : c3A i E C.rk ∈ surg l A G (c3A i E C.rk) (c3G α' β γ (c3A i E C.rk).fn C.fn G.rk) :=
      List.mem_cons_self
    have hmemG : c3G α' β γ (c3A i E C.rk).fn C.fn G.rk ∈
        surg l A G (c3A i E C.rk) (c3G α' β γ (c3A i E C.rk).fn C.fn G.rk) :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have T : ∀ r g, Avail l r g → ¬ Twin A.fn g →
        Avail (surg l A G (c3A i E C.rk) (c3G α' β γ (c3A i E C.rk).fn C.fn G.rk)) (2 * r) g := by
      intro r g hg hng
      apply surg_transfer _ _ _ _ hg
      intro x hx' hx hxr hxt
      rcases hx' with h | h
      · rw [h] at hxt; exact absurd hxt hng
      · rw [h] at hxr hxt
        exact Or.inr ⟨_, hmemG, by show 2 * G.rk < 2 * r; omega, by rw [hfn]; exact hxt⟩
    have hnet : Net (surg l A G (c3A i E C.rk) (c3G α' β γ (c3A i E C.rk).fn C.fn G.rk)) := by
      apply surg_net hl A G _ _ (by show 2 * C.rk + 1 ≠ 2 * G.rk; omega)
      · intro nd hnd h1 h2
        have : nd.rk ≠ G.rk := fun h => h2 (rk_inj hl hnd hG h)
        constructor
        · show 2 * nd.rk ≠ 2 * C.rk + 1; omega
        · show 2 * nd.rk ≠ 2 * G.rk; omega
      · exact ⟨Or.inl (Or.inr ⟨i, false, by funext x; simp [c3A]⟩),
          (T C.rk E (Or.inr ⟨N, hN, hNr, hNt⟩) hEA).mono (fun a h => h)
            (by show 2 * C.rk ≤ 2 * C.rk + 1; omega)⟩
      · exact ⟨Or.inr ⟨_, hmemA, by show 2 * C.rk + 1 < 2 * G.rk; omega, Twin.refl _⟩,
          Or.inr ⟨dbl C, mem_surg_old hC (Ne.symm cfg.hAC) hCG, by show 2 * C.rk < 2 * G.rk; omega,
            Twin.refl _⟩⟩
      · intro nd hnd h1 h2
        exact ⟨T _ _ (hl.2 nd hnd).1 (fun ht => h2 (hAu nd hnd (Or.inl ht))),
          T _ _ (hl.2 nd hnd).2 (fun ht => h2 (hAu nd hnd (Or.inr ht)))⟩
    have hcomp : Computes (surg l A G (c3A i E C.rk) (c3G α' β γ (c3A i E C.rk).fn C.fn G.rk)) f := by
      obtain ⟨r, hr⟩ := hmin.2.1
      exact ⟨2 * r, T r f hr hAout⟩
    have hlen := surg_len hA hG hAG (c3A i E C.rk) (c3G α' β γ (c3A i E C.rk).fn C.fn G.rk)
    have hmin' := surg_min hmin hnet hcomp hlen
    refine ⟨_, hmin', hlen, ?_⟩
    have hv := ve_surg hA hG hAG (c3A i E C.rk) (c3G α' β γ (c3A i E C.rk).fn C.fn G.rk)
    have hnl : ∀ s : Fn n, ¬ Triv s → lv s = 0 := by
      intro s hs
      apply lv_not
      rintro p ⟨b, hb⟩
      exact hs (Or.inr ⟨p, b, hb⟩)
    have hvA : ve1 A = 2 := by
      unfold ve1
      rcases cfg.hAsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [lv_lit h1, lv_lit h2]
      · rw [lv_lit h1, lv_lit h2]
    have hvA' : ve1 (c3A i E C.rk) = 1 := by
      show lv (fun x => x i) + lv E = 1
      rw [lv_lit (p := i) ⟨false, by funext x; simp⟩, hnl E hET]
    have hvG' : ve1 (c3G α' β γ (c3A i E C.rk).fn C.fn G.rk) = 0 := by
      show lv (c3A i E C.rk).fn + lv C.fn = 0
      rw [hnl _ (fun h => hmin'.no_erase hmemA (Or.inl h)), hnl _ hntC]
    omega

/-! ### The entry: every least net is in case (a) or has a configuration -/

theorem first_gate' (hn : 2 ≤ n) (f : Fn n) (hsep : ∀ i j, i ≠ j → Sep f i j) (l : List (Node n))
    (hl : Net l) (hf : Computes l f) (hred : ∀ nd ∈ l, ¬ Avail l nd.rk nd.fn) :
    ∃ G ∈ l, (∀ nd ∈ l, G.rk ≤ nd.rk) ∧ ∃ i j, i ≠ j ∧ Lit i G.u ∧ Lit j G.w ∧
      ∃ nd2 ∈ l, nd2 ≠ G ∧ (Reads nd2 i ∨ Reads nd2 j) := by
  have hnt := sep_not_triv hn f hsep
  obtain ⟨r, hf⟩ := hf
  have hne : l ≠ [] := by
    rintro rfl
    rcases hf with h | ⟨a, ha, -⟩
    · exact hnt h
    · simp at ha
  obtain ⟨G, hG, hmin⟩ := exists_min l hne
  have hsrc : ∀ s, Avail l G.rk s → Triv s := by
    rintro s (h | ⟨a, ha, har, -⟩)
    · exact h
    · have := hmin a ha; omega
  have hGu := hsrc _ (hl.2 G hG).1
  have hGw := hsrc _ (hl.2 G hG).2
  have hGfn : ¬ Triv G.fn := fun h => hred G hG (Or.inl h)
  have hu : ∃ i b, G.u = fun x => xor (x i) b := by
    rcases hGu with ⟨b, hb⟩ | h
    · exfalso; apply hGfn
      have e : G.fn = fun x => G.op b (G.w x) := by funext x; simp [Node.fn, hb]
      rw [e]; exact hGw.post (G.op b)
    · exact h
  have hw : ∃ i b, G.w = fun x => xor (x i) b := by
    rcases hGw with ⟨b, hb⟩ | h
    · exfalso; apply hGfn
      have e : G.fn = fun x => G.op (G.u x) b := by funext x; simp [Node.fn, hb]
      rw [e]; exact hGu.post (fun t => G.op t b)
    · exact h
  obtain ⟨i, b, hb⟩ := hu
  obtain ⟨j, b', hb'⟩ := hw
  have hij : i ≠ j := by
    rintro rfl
    apply hGfn
    have e : G.fn = fun x => G.op (xor (x i) b) (xor (x i) b') := by funext x; simp [Node.fn, hb, hb']
    rw [e]
    exact Triv.post (w := fun x => x i) (Or.inr ⟨i, false, by funext x; simp⟩)
      (fun t => G.op (xor t b) (xor t b'))
  have hRi : Reads G i := Or.inl ⟨b, hb⟩
  have hRj : Reads G j := Or.inr ⟨b', hb'⟩
  refine ⟨G, hG, hmin, i, j, hij, ⟨b, hb⟩, ⟨b', hb'⟩, ?_⟩
  by_contra hno
  push_neg at hno
  have hinv : ∀ r, ∀ nd ∈ l, nd.rk = r → ∀ x x' : Fin n → Bool,
      (∀ k, k ≠ i → k ≠ j → x k = x' k) → G.fn x = G.fn x' → nd.fn x = nd.fn x' := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro nd hnd hr x x' hxx hg
      by_cases hndG : nd = G
      · rw [hndG]; exact hg
      have hs : ∀ s : Fn n, Avail l nd.rk s → (∀ p, Lit p s → p ≠ i ∧ p ≠ j) → s x = s x' := by
        rintro s ((⟨c, rfl⟩ | ⟨k, c, rfl⟩) | ⟨a, ha, har, c, rfl⟩) hlit
        · rfl
        · have := hlit k ⟨c, rfl⟩
          show xor (x k) c = xor (x' k) c
          rw [hxx k this.1 this.2]
        · show xor (a.fn x) c = xor (a.fn x') c
          rw [ih a.rk (by omega) a ha rfl x x' hxx hg]
      have h1 := hs nd.u (hl.2 nd hnd).1 (fun p hp =>
        ⟨fun h => (hno nd hnd hndG).1 (Or.inl (h ▸ hp)), fun h => (hno nd hnd hndG).2 (Or.inl (h ▸ hp))⟩)
      have h2 := hs nd.w (hl.2 nd hnd).2 (fun p hp =>
        ⟨fun h => (hno nd hnd hndG).1 (Or.inr (h ▸ hp)), fun h => (hno nd hnd hndG).2 (Or.inr (h ▸ hp))⟩)
      show nd.op (nd.u x) (nd.w x) = nd.op (nd.u x') (nd.w x')
      rw [h1, h2]
  have hfi : ∀ x x' : Fin n → Bool, (∀ k, k ≠ i → k ≠ j → x k = x' k) → G.fn x = G.fn x' →
      f x = f x' := by
    intro x x' hxx hg
    rcases hf with h | ⟨a, ha, -, c, hc⟩
    · exact absurd h hnt
    · rw [hc]; show xor (a.fn x) c = xor (a.fn x') c
      rw [hinv a.rk a ha rfl x x' hxx hg]
  have hGv : ∀ (z : Fin n → Bool) (a c : Bool), G.fn (upd z i j a c) = G.op (xor a b) (xor c b') := by
    intro z a c
    simp [Node.fn, hb, hb', upd, Function.update_apply, hij]
  have hag : ∀ (z : Fin n → Bool) (a c a' c' : Bool), ∀ k, k ≠ i → k ≠ j →
      upd z i j a c k = upd z i j a' c' k := by
    intro z a c a' c' k hki hkj
    simp [upd, Function.update_apply, hki, hkj]
  have hpig : ∀ p q r : Bool, p = q ∨ q = r ∨ p = r := by decide
  obtain ⟨⟨z1, h1⟩, ⟨z2, h2⟩, ⟨z3, h3⟩⟩ := hsep i j hij
  rcases hpig (G.op (xor false b) (xor false b')) (G.op (xor false b) (xor true b'))
    (G.op (xor true b) (xor true b')) with h | h | h
  · exact h1 (hfi _ _ (hag z1 _ _ _ _) (by rw [hGv, hGv]; exact h))
  · exact h2 (hfi _ _ (hag z2 _ _ _ _) (by rw [hGv, hGv]; exact h))
  · exact h3 (hfi _ _ (hag z3 _ _ _ _) (by rw [hGv, hGv]; exact h))

/-- Not case (a). -/
def NoA (l : List (Node n)) : Prop :=
  ¬ ∃ p N N', N ∈ l ∧ N' ∈ l ∧ N ≠ N' ∧ Reads N p ∧ Reads N' p ∧
    ((∃ N'' ∈ l, N'' ≠ N ∧ N'' ≠ N' ∧ Reads N'' p) ∨ KillAt N p)

private theorem wm__gh_jkivilin_0f76ee98_8 : True := trivial

theorem NoA.three {l : List (Node n)} (h : NoA l) {p : Fin n} {N N' N'' : Node n} (hN : N ∈ l)
    (hN' : N' ∈ l) (hN'' : N'' ∈ l) (h1 : N ≠ N') (h2 : N'' ≠ N) (h3 : N'' ≠ N') (hR : Reads N p)
    (hR' : Reads N' p) (hR'' : Reads N'' p) : False :=
  h ⟨p, N, N', hN, hN', h1, hR, hR', Or.inl ⟨N'', hN'', h2, h3, hR''⟩⟩

theorem NoA.kill {l : List (Node n)} (h : NoA l) {p : Fin n} {N N' : Node n} (hN : N ∈ l)
    (hN' : N' ∈ l) (h1 : N ≠ N') (hR : Reads N p) (hR' : Reads N' p) : ¬ KillAt N p :=
  fun hk => h ⟨p, N, N', hN, hN', h1, hR, hR', Or.inr hk⟩

/-- `A` reads `x_i` and `x_j`; `C` is the other reader of `x_j`; the other readers of `x_i` (at most one)
are in `Bs` and lie above `C`. -/
structure St (l : List (Node n)) (i j : Fin n) (A C : Node n) (Bs : List (Node n)) : Prop where
  hij : i ≠ j
  hA : A ∈ l
  hAmin : ∀ nd ∈ l, A.rk ≤ nd.rk
  hAsrc : (Lit i A.u ∧ Lit j A.w) ∨ (Lit j A.u ∧ Lit i A.w)
  hC : C ∈ l
  hCA : C ≠ A
  hCj : Reads C j
  hRj : ∀ nd ∈ l, Reads nd j → nd = A ∨ nd = C
  hBs : ∀ B ∈ Bs, B ∈ l ∧ B ≠ A ∧ Reads B i ∧ C.rk < B.rk
  hRi : ∀ nd ∈ l, Reads nd i → nd = A ∨ nd ∈ Bs
  hlen : Bs.length ≤ 1

theorem xorA {l : List (Node n)} {f : Fn n} (hmin : Min l f) {i j : Fin n} {A : Node n} (hA : A ∈ l)
    (hij : i ≠ j) (hAsrc : (Lit i A.u ∧ Lit j A.w) ∨ (Lit j A.u ∧ Lit i A.w)) (hk : ¬ KillAt A j) :
    ∃ cA, ∀ x, A.fn x = xor (xor (x i) (x j)) cA := by
  have hRj : Reads A j := by
    rcases hAsrc with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨EA, c, hsrc, hfn⟩ := xor_reader hmin hA hRj hk
  have hEA : Lit i EA := by
    rcases hAsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hsrc with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact absurd (lit_unique h1 h3) hij
    · rw [← h4]; exact h1
    · rw [← h4]; exact h2
    · exact absurd (lit_unique h2 h3) hij
  obtain ⟨b, hb⟩ := hEA
  refine ⟨xor b c, fun x => ?_⟩
  rw [hfn, hb]; beta_reduce
  generalize x i = t; generalize x j = s
  cases t <;> cases s <;> cases b <;> cases c <;> rfl

theorem mk_cfg {l : List (Node n)} {f : Fn n} (hmin : Min l f) (hno : NoA l) {i j : Fin n}
    {A C : Node n} {Bs : List (Node n)} (st : St l i j A C Bs) :
    ∃ E cA cC, Cfg l i j A C E cA cC ∧
      ∀ nd ∈ l, ∀ nd' ∈ l, Reads nd i → Reads nd' i → nd = A ∨ nd' = A ∨ nd = nd' := by
  have hRAj : Reads A j := by
    rcases st.hAsrc with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨cA, hAfn⟩ := xorA hmin st.hA st.hij st.hAsrc
    (hno.kill st.hA st.hC (Ne.symm st.hCA) hRAj st.hCj)
  obtain ⟨E, cC, hCsrc, hCfn⟩ := xor_reader hmin st.hC st.hCj
    (hno.kill st.hC st.hA st.hCA st.hCj hRAj)
  refine ⟨E, cA, cC, ⟨st.hij, st.hA, st.hC, Ne.symm st.hCA, st.hAmin, st.hAsrc, hAfn, hCsrc, hCfn,
-- github.com/jkivilin/pequalnp-related-findings · counting-mod-3/lean/Mod3.lean · wm__gh_jkivilin_0f76ee98_9
    st.hRj, ?_⟩, ?_⟩
  · intro nd hnd hR
    rcases st.hRi nd hnd hR with h | h
    · exact Or.inl h
    · exact Or.inr (st.hBs nd h).2.2.2.le
  · intro nd hnd nd' hnd' hR hR'
    rcases st.hRi nd hnd hR with h | h
    · exact Or.inl h
    rcases st.hRi nd' hnd' hR' with h' | h'
    · exact Or.inr (Or.inl h')
    right; right
    have hlen := st.hlen
    match Bs, h, h', hlen with
    | [B], h, h', _ =>
      rw [List.mem_singleton] at h h'
      rw [h, h']
    | _ :: _ :: _, _, _, hlen => simp at hlen

private theorem wm__gh_jkivilin_0f76ee98_9 : True := trivial

theorem mk_state {l : List (Node n)} {f : Fn n} (hmin : Min l f) (hno : NoA l) {i j : Fin n}
    {A C : Node n} (hij : i ≠ j) (hA : A ∈ l) (hAmin : ∀ nd ∈ l, A.rk ≤ nd.rk)
    (hAsrc : (Lit i A.u ∧ Lit j A.w) ∨ (Lit j A.u ∧ Lit i A.w)) (hC : C ∈ l) (hCA : C ≠ A)
    (hCj : Reads C j)
    (hCmin : ∀ nd ∈ l, nd ≠ A → Reads nd i ∨ Reads nd j → C.rk ≤ nd.rk) :
    ∃ Bs, St l i j A C Bs := by
  have hRAj : Reads A j := by
    rcases hAsrc with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  have hRAi : Reads A i := by
    rcases hAsrc with ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hRj : ∀ nd ∈ l, Reads nd j → nd = A ∨ nd = C := by
    intro nd hnd hR
    by_contra h
    push_neg at h
    exact hno.three hA hC hnd (Ne.symm hCA) h.1 h.2 hRAj hCj hR
  have hCi : ¬ Reads C i := by
    intro hR
    obtain ⟨cA, hAfn⟩ := xorA hmin hA hij hAsrc (hno.kill hA hC (Ne.symm hCA) hRAj hCj)
    obtain ⟨E, cC, hCsrc, hCfn⟩ := xor_reader hmin hC hCj (hno.kill hC hA hCA hCj hRAj)
    have hE : Lit i E := by
      rcases hCsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hR with h3 | h3
      · exact absurd (lit_unique h3 h1) hij
      · rw [← h2]; exact h3
      · rw [← h2]; exact h3
      · exact absurd (lit_unique h3 h1) hij
    obtain ⟨b, hb⟩ := hE
    apply hCA
    apply (hmin.twin_eq hA hC _).symm
    refine ⟨xor (xor b cA) cC, funext fun x => ?_⟩
    rw [hCfn, hAfn, hb]; beta_reduce
    generalize x i = t; generalize x j = s
    cases t <;> cases s <;> cases b <;> cases cA <;> cases cC <;> rfl
  by_cases hB : ∃ B ∈ l, B ≠ A ∧ Reads B i
  · obtain ⟨B, hBl, hBA, hBi⟩ := hB
    have hBC : B ≠ C := fun h => hCi (h ▸ hBi)
    have hrk : C.rk < B.rk := by
      have h1 := hCmin B hBl hBA (Or.inl hBi)
      have h2 : C.rk ≠ B.rk := fun h => hBC (rk_inj hmin.1 hC hBl h).symm
      omega
    refine ⟨[B], ⟨hij, hA, hAmin, hAsrc, hC, hCA, hCj, hRj, ?_, ?_, by simp⟩⟩
    · intro B' hB'
      rw [List.mem_singleton] at hB'
      rw [hB']; exact ⟨hBl, hBA, hBi, hrk⟩
    · intro nd hnd hR
      by_contra h
      push_neg at h
      exact hno.three hA hBl hnd (Ne.symm hBA) h.1 (fun h' => h.2 (by rw [h']; simp)) hRAi hBi hR
  · push_neg at hB
    refine ⟨[], ⟨hij, hA, hAmin, hAsrc, hC, hCA, hCj, hRj, by simp, ?_, by simp⟩⟩
    intro nd hnd hR
    by_contra h
    exact hB nd hnd (fun h' => h (Or.inl h')) hR

theorem ab_lt {l : List (Node n)} {H : Node n} (hH : H ∈ l) {r : ℕ} (hr : r < H.rk) :
    ab l H.rk + 1 ≤ ab l r := by
  have e1 := (List.perm_cons_erase hH).countP_eq (fun nd : Node n => decide (r < nd.rk))
  have e2 := (List.perm_cons_erase hH).countP_eq (fun nd : Node n => decide (H.rk < nd.rk))
  have e3 : (l.erase H).countP (fun nd : Node n => decide (H.rk < nd.rk)) ≤
      (l.erase H).countP (fun nd : Node n => decide (r < nd.rk)) := by
    apply List.countP_mono_left
    intro x _ hx
    rw [decide_eq_true_eq] at hx ⊢; omega
  rw [List.countP_cons] at e1 e2
  simp only [decide_eq_true_eq] at e1 e2
  rw [if_pos hr] at e1
  rw [if_neg (lt_irrefl _)] at e2
  unfold ab
  omega

theorem ab_lt2 {l : List (Node n)} {B H : Node n} (hB : B ∈ l) (hH : H ∈ l) (hBH : B ≠ H) {r : ℕ}
    (hr : r < B.rk) (hr' : B.rk < H.rk) : ab l H.rk + 2 ≤ ab l r := by
  have hB' : B ∈ l.erase H := (List.mem_erase_of_ne hBH).2 hB
  have e1 := (List.perm_cons_erase hH).countP_eq (fun nd : Node n => decide (r < nd.rk))
  have e2 := (List.perm_cons_erase hH).countP_eq (fun nd : Node n => decide (H.rk < nd.rk))
  have e1' := (List.perm_cons_erase hB').countP_eq (fun nd : Node n => decide (r < nd.rk))
  have e2' := (List.perm_cons_erase hB').countP_eq (fun nd : Node n => decide (H.rk < nd.rk))
  have e3 : ((l.erase H).erase B).countP (fun nd : Node n => decide (H.rk < nd.rk)) ≤
      ((l.erase H).erase B).countP (fun nd : Node n => decide (r < nd.rk)) := by
    apply List.countP_mono_left
    intro x _ hx
    rw [decide_eq_true_eq] at hx ⊢; omega
  rw [List.countP_cons] at e1 e2 e1' e2'
  simp only [decide_eq_true_eq] at e1 e2 e1' e2'
  rw [if_pos (by omega)] at e1
  rw [if_neg (lt_irrefl _)] at e2
  rw [if_pos hr] at e1'
  rw [if_neg (by omega)] at e2'
  unfold ab
  omega

/-! ### The inductions -/

/-- Three nodes fewer on one input fewer, or five nodes fewer on two inputs fewer. -/
def Concl (v : ℕ → Bool) (n L : ℕ) : Prop :=
  (∃ c : Bool, ∃ l' : List (Node (n + 1)), Net l' ∧ Computes l' (fun y => v (cnt y + c.toNat)) ∧
    l'.length + 3 ≤ L) ∨
  (∃ l' : List (Node n), Net l' ∧ Computes l' (fun y => v (cnt y + 1)) ∧ l'.length + 5 ≤ L)

structure Hyp (v : ℕ → Bool) (n : ℕ) : Prop where
  hS : ∀ i j : Fin (n + 2), i ≠ j → Sep (fun x => v (cnt x)) i j
  hnc1 : ∀ c : Bool, ¬ ∃ d, (fun y : Fin (n + 1) → Bool => v (cnt y + c.toNat)) = fun _ => d
  hnc2 : ¬ ∃ d, (fun y : Fin n → Bool => v (cnt y + 1)) = fun _ => d
  hD : ∀ i j m : Fin (n + 2), i ≠ j → m ≠ i → m ≠ j → ∀ a c : Bool, ∃ x : Fin (n + 2) → Bool,
    x i = a ∧ x m = c ∧ v (cnt x) ≠ v (cnt (Function.update x j (!(x j))))

theorem Hyp.hnt {v : ℕ → Bool} {n : ℕ} (hyp : Hyp v n) :
    ¬ Triv (fun x : Fin (n + 2) → Bool => v (cnt x)) :=
  sep_not_triv (by omega) _ hyp.hS

theorem of_caseA {v : ℕ → Bool} {n : ℕ} (hyp : Hyp v n) {l : List (Node (n + 2))}
    (hmin : Min l (fun x => v (cnt x))) (h : ¬ NoA l) : Concl v n l.length := by
  obtain ⟨p, N, N', hN, hN', hNN, hR, hR', h3⟩ := not_not.1 h
  exact Or.inl (case_a v hyp.hnc1 l hmin hyp.hnt p N N' hN hN' hNN hR hR' h3)

theorem inner (v : ℕ → Bool) (n : ℕ) (hyp : Hyp v n) (L V : ℕ)
    (outer : ∀ l : List (Node (n + 2)), Min l (fun x => v (cnt x)) → l.length = L → ve l < V →
      Concl v n L) :
    ∀ M, ∀ (l : List (Node (n + 2))) (i j : Fin (n + 2)) (A C : Node (n + 2))
      (Bs : List (Node (n + 2))), Min l (fun x => v (cnt x)) → l.length = L → ve l = V →
      St l i j A C Bs → ab l C.rk + (Bs.map (fun B => ab l B.rk)).sum = M → Concl v n L := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro l i j A C Bs hmin hL hV st hM
    by_cases hno : NoA l
    swap
    · rw [← hL]; exact of_caseA hyp hmin hno
    obtain ⟨E, cA, cC, cfg, hRi2⟩ := mk_cfg hmin hno st
    obtain ⟨hAout, hCout⟩ := not_out v hyp.hnc2 hmin cfg
    rcases e2_count v hyp.hnc2 hmin hyp.hnt cfg with
      h5 | ⟨H, hH, hHu, huniq, hk⟩ | ⟨G, hG, hGA, hGC, hAu, hCu, hkill⟩
    · rw [← hL]; exact Or.inr h5
    · obtain ⟨l', C', E', c', hmin', hlen', hve', hA', hC', hCrk, hAmin', hCsrc', hCfn', hRj', hRi',
        hab1, hab2, hrk, hHi, hold⟩ :=
        chain_step hmin hyp.hnt cfg (hyp.hS i j cfg.hij).2.2 hRi2 hCout hH hHu huniq hk
      by_cases hno' : NoA l'
      swap
      · rw [← hL, ← hlen']; exact of_caseA hyp hmin' hno'
      have hdA : (dbl A).rk = 2 * A.rk := rfl
      have hCA' : C' ≠ dbl A := by
        intro h
        have := congrArg Node.rk h
        rw [hCrk, hdA] at this; omega
      have hRiB : ∀ x ∈ l', Reads x i → x = dbl A ∨ ∃ B ∈ Bs, x = dbl B := by
        intro x hx hR
        obtain ⟨nd, hnd, hRnd, rfl⟩ := hRi' x hx hR
        rcases st.hRi nd hnd hRnd with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr ⟨nd, h, rfl⟩
      have habH := ab_lt hH hrk
      rcases Bs with _ | ⟨B, _ | ⟨B2, Bs⟩⟩
      · have st' : St l' i j (dbl A) C' [] :=
          ⟨st.hij, hA', hAmin', st.hAsrc, hC', hCA', Or.inl hCsrc'.1, hRj', by simp, by
            intro x hx hR
            rcases hRiB x hx hR with h | ⟨B, hB, -⟩
            · exact Or.inl h
            · simp at hB, by simp⟩
        refine ih _ ?_ l' i j (dbl A) C' [] hmin' (by omega) (by omega) st' rfl
        rw [hCrk, hab1]
        simp only [List.map_nil, List.sum_nil] at hM ⊢
        omega
      · obtain ⟨hBl, hBA, hBi, hCB⟩ := st.hBs B (by simp)
        have hBH : B ≠ H := fun h => hHi (h ▸ hBi)
        have hBC : B ≠ C := Ne.symm (ne_of_rk_lt hCB)
        have hBl' : dbl B ∈ l' := hold B hBl hBC hBH
        have hdB : (dbl B).rk = 2 * B.rk := rfl
        have hrkBH : B.rk ≠ H.rk := fun h => hBH (rk_inj hmin.1 hBl hH h)
        have hrkBA : B.rk ≠ A.rk := fun h => hBA (rk_inj hmin.1 hBl st.hA h)
        have hBA' : dbl B ≠ dbl A := by
          intro h
          have := congrArg Node.rk h
          rw [hdA, hdB] at this; omega
        have h2 := hab2 B.rk
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hM
        by_cases hlt : H.rk < B.rk
        · have st' : St l' i j (dbl A) C' [dbl B] :=
            ⟨st.hij, hA', hAmin', st.hAsrc, hC', hCA', Or.inl hCsrc'.1, hRj', by
              intro B' hB'
              rw [List.mem_singleton] at hB'
              rw [hB']
              exact ⟨hBl', hBA', hBi, by rw [hCrk, hdB]; omega⟩, by
              intro x hx hR
              rcases hRiB x hx hR with h | ⟨B', hB', h⟩
              · exact Or.inl h
              · rw [List.mem_singleton] at hB'
                rw [h, hB']; exact Or.inr (by simp), by simp⟩
          refine ih _ ?_ l' i j (dbl A) C' [dbl B] hmin' (by omega) (by omega) st' rfl
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [hCrk, hab1, hdB]
          rw [if_neg (by omega), if_neg (by omega)] at h2
          omega
        · have st' : St l' j i (dbl A) (dbl B) [C'] :=
            ⟨Ne.symm st.hij, hA', hAmin', st.hAsrc.symm, hBl', hBA', hBi, by
              intro x hx hR
              rcases hRiB x hx hR with h | ⟨B', hB', h⟩
              · exact Or.inl h
              · rw [List.mem_singleton] at hB'
                rw [h, hB']; exact Or.inr rfl, by
              intro B' hB'
              rw [List.mem_singleton] at hB'
              rw [hB']
              exact ⟨hC', hCA', Or.inl hCsrc'.1, by rw [hCrk, hdB]; omega⟩, by
              intro x hx hR
              rcases hRj' x hx hR with h | h
              · exact Or.inl h
              · exact Or.inr (by rw [h]; simp), by simp⟩
          have hab3 := ab_lt2 hBl hH hBH hCB (by omega)
          refine ih _ ?_ l' j i (dbl A) (dbl B) [C'] hmin' (by omega) (by omega) st' rfl
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [hCrk, hab1, hdB]
          rw [if_neg (by omega), if_pos (by omega)] at h2
          omega
      · have := st.hlen
        simp at this
    · obtain ⟨l'', hmin'', hlen'', hve''⟩ := case3 hmin hyp.hnt cfg hAout hCout hG hGA hGC hAu hCu
        hkill (fun m hmi hmj a c => hyp.hD i j m cfg.hij hmi hmj a c)
      exact outer l'' hmin'' (by omega) (by omega)

theorem outer_all (v : ℕ → Bool) (n : ℕ) (hyp : Hyp v n) (L : ℕ) :
    ∀ V, ∀ l : List (Node (n + 2)), Min l (fun x => v (cnt x)) → l.length = L → ve l = V →
      Concl v n L := by
  intro V
  induction V using Nat.strong_induction_on with
  | _ V ihV =>
    intro l hmin hL hV
    have outer : ∀ l' : List (Node (n + 2)), Min l' (fun x => v (cnt x)) → l'.length = L →
        ve l' < V → Concl v n L := fun l' h1 h2 h3 => ihV (ve l') h3 l' h1 h2 rfl
    by_cases hno : NoA l
-- github.com/jkivilin/pequalnp-related-findings · counting-mod-3/lean/Mod3.lean · wm__gh_jkivilin_0f76ee98_10
    swap
    · rw [← hL]; exact of_caseA hyp hmin hno
    obtain ⟨A, hA, hAmin, i, j, hij, hLi, hLj, nd2, hnd2, hnd2A, hnd2R⟩ :=
      first_gate' (by omega) _ hyp.hS l hmin.1 hmin.2.1 (fun nd hnd => hmin.no_erase hnd)
    classical
    have hne : l.filter (fun nd => decide (nd ≠ A ∧ (Reads nd i ∨ Reads nd j))) ≠ [] := by
      intro h
      have : nd2 ∈ l.filter (fun nd => decide (nd ≠ A ∧ (Reads nd i ∨ Reads nd j))) :=
        List.mem_filter.2 ⟨hnd2, decide_eq_true ⟨hnd2A, hnd2R⟩⟩
      rw [h] at this
      simp at this
    obtain ⟨C, hCmem, hCmin⟩ := exists_min _ hne
    obtain ⟨hCl, hCp⟩ := List.mem_filter.1 hCmem
    have hCp' : C ≠ A ∧ (Reads C i ∨ Reads C j) := of_decide_eq_true hCp
    have hCmin' : ∀ nd ∈ l, nd ≠ A → Reads nd i ∨ Reads nd j → C.rk ≤ nd.rk :=
      fun nd hnd h1 h2 => hCmin nd (List.mem_filter.2 ⟨hnd, decide_eq_true ⟨h1, h2⟩⟩)
    rcases hCp'.2 with hCi | hCj
    · obtain ⟨Bs, st⟩ := mk_state hmin hno (Ne.symm hij) hA hAmin (Or.inr ⟨hLi, hLj⟩) hCl hCp'.1 hCi
        (fun nd hnd h1 h2 => hCmin' nd hnd h1 h2.symm)
      exact inner v n hyp L V outer _ l j i A C Bs hmin hL hV st rfl
    · obtain ⟨Bs, st⟩ := mk_state hmin hno hij hA hAmin (Or.inl ⟨hLi, hLj⟩) hCl hCp'.1 hCj hCmin'
      exact inner v n hyp L V outer _ l i j A C Bs hmin hL hV st rfl

private theorem wm__gh_jkivilin_0f76ee98_10 : True := trivial

theorem step (v : ℕ → Bool) (n : ℕ) (hyp : Hyp v n) (l : List (Node (n + 2))) (hl : Net l)
    (hf : Computes l (fun x => v (cnt x))) : Concl v n l.length := by
  obtain ⟨l0, hmin, hle⟩ := exists_min_net hl hf
  rcases outer_all v n hyp l0.length (ve l0) l0 hmin rfl rfl with ⟨c, l', h1, h2, h3⟩ | ⟨l', h1, h2, h3⟩
  · exact Or.inl ⟨c, l', h1, h2, by omega⟩
  · exact Or.inr ⟨l', h1, h2, by omega⟩

/-! ### The hypotheses for value vectors all of whose windows have three different pairs -/

def AllWin (v : ℕ → Bool) : Prop := ∀ m, Win v m

theorem allWin_shift {v : ℕ → Bool} (hw : AllWin v) (s : ℕ) : AllWin (fun t => v (t + s)) := by
  intro m
  have h := hw (m + s)
  unfold Win at h ⊢
  beta_reduce
  have e1 : m + 1 + s = m + s + 1 := by omega
  have e2 : m + 2 + s = m + s + 2 := by omega
  have e3 : m + 3 + s = m + s + 3 := by omega
  rw [e1, e2, e3]
  exact h

theorem exCnt : ∀ (N t : ℕ), t ≤ N → ∃ y : Fin N → Bool, cnt y = t := by
  intro N
  induction N with
  | zero => intro t ht; exact ⟨fun _ => false, by simp [cnt]; omega⟩
  | succ N ih =>
    intro t ht
    rcases Nat.eq_zero_or_pos t with h | h
    · exact ⟨fun _ => false, by simp [cnt, h]⟩
    · obtain ⟨y, hy⟩ := ih (t - 1) (by omega)
      exact ⟨ins 0 true y, by rw [cnt_ins, hy]; simp; omega⟩

theorem nonconst {v : ℕ → Bool} (hw : AllWin v) (N : ℕ) (hN : 2 ≤ N) (s : ℕ) :
    ¬ ∃ d, (fun y : Fin N → Bool => v (cnt y + s)) = fun _ => d := by
  rintro ⟨d, hd⟩
  obtain ⟨y0, h0⟩ := exCnt N 0 (by omega)
  obtain ⟨y1, h1⟩ := exCnt N 1 (by omega)
  obtain ⟨y2, h2⟩ := exCnt N 2 (by omega)
  have e0 : v (0 + s) = d := by have := congrFun hd y0; simp only [h0] at this; exact this
  have e1 : v (1 + s) = d := by have := congrFun hd y1; simp only [h1] at this; exact this
  have e2 : v (2 + s) = d := by have := congrFun hd y2; simp only [h2] at this; exact this
  rw [Nat.zero_add] at e0
  rw [Nat.add_comm] at e1 e2
  rcases (hw s).1 with h | h
  · exact h (by rw [e0, e1])
  · exact h (by rw [e1, e2])

theorem exZ3 {N : ℕ} (i j m : Fin N) (t : ℕ) (ht : t + 3 ≤ N) :
    ∃ z : Fin N → Bool, z i = false ∧ z j = false ∧ z m = false ∧ cnt z = t := by
  classical
  have hcard : t ≤ (((Finset.univ.erase i).erase j).erase m).card := by
    have h1 : (Finset.univ.erase i).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    have h2 := Finset.pred_card_le_card_erase (s := Finset.univ.erase i) (a := j)
    have h3 := Finset.pred_card_le_card_erase (s := (Finset.univ.erase i).erase j) (a := m)
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
  have hi : i ∉ T := fun h => by have := hT h; simp at this
  have hj : j ∉ T := fun h => by have := hT h; simp at this
  have hm : m ∉ T := fun h => by have := hT h; simp at this
  refine ⟨fun k => decide (k ∈ T), by simp [hi], by simp [hj], by simp [hm], ?_⟩
  have h : ∀ k : Fin N, (decide (k ∈ T)).toNat = if k ∈ T then 1 else 0 := by
    intro k; by_cases hk : k ∈ T <;> simp [hk]
  simp only [cnt, h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp [hTc]

theorem hyp_of {v : ℕ → Bool} (hw : AllWin v) (n : ℕ) (hn : 3 ≤ n) : Hyp v n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact sep_of_win v 0 (by omega) (hw 0) i j hij
  · intro c
    exact nonconst hw (n + 1) (by omega) c.toNat
  · exact nonconst hw n (by omega) 1
  · intro i j m hij hmi hmj a c
    have key : ∀ t, t + 3 ≤ n + 2 → v (t + a.toNat + c.toNat) ≠ v (t + a.toNat + c.toNat + 1) →
        ∃ x : Fin (n + 2) → Bool, x i = a ∧ x m = c ∧
          v (cnt x) ≠ v (cnt (Function.update x j (!(x j)))) := by
      intro t ht hv
      obtain ⟨z, hzi, hzj, hzm, hc⟩ := exZ3 i j m t ht
      have hxj : upd z i m a c j = false := by
        simp [upd, Function.update_apply, Ne.symm hij, Ne.symm hmj, hzj]
      refine ⟨upd z i m a c, upd_i z (Ne.symm hmi) a c, upd_j z i m a c, ?_⟩
      rw [hxj]
      show v (cnt (upd z i m a c)) ≠ v (cnt (Function.update (upd z i m a c) j true))
      rw [cnt_update hxj, cnt_upd hzi hzm (Ne.symm hmi), hc]
      exact hv
    rcases (hw (a.toNat + c.toNat)).1 with h | h
    · apply key 0 (by omega)
      rw [Nat.zero_add]; exact h
    · apply key 1 (by omega)
      have e1 : 1 + a.toNat + c.toNat = a.toNat + c.toNat + 1 := by omega
      have e2 : 1 + a.toNat + c.toNat + 1 = a.toNat + c.toNat + 2 := by omega
      rw [e2, e1]; exact h

/-- **Stockmeyer's floor** for symmetric functions all of whose windows have three different pairs. -/
theorem floor : ∀ k, ∀ v : ℕ → Bool, AllWin v → ∀ n, 2 * k + 3 ≤ n → ∀ l : List (Node n), Net l →
    Computes l (fun x => v (cnt x)) → 2 * n + k ≤ l.length + 3 := by
  intro k
  induction k with
  | zero =>
    intro v hw n hn l hl hf
    have := base n (by omega) v (Or.inr ⟨0, by omega, hw 0⟩) l hl hf
    omega
  | succ k ih =>
    intro v hw n hn l hl hf
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    rcases step v n' (hyp_of hw n' (by omega)) l hl hf with ⟨c, l', h1, h2, h3⟩ | ⟨l', h1, h2, h3⟩
    · have := ih (fun t => v (t + c.toNat)) (allWin_shift hw _) (n' + 1) (by omega) l' h1 h2
      omega
    · have := ih (fun t => v (t + 1)) (allWin_shift hw _) n' (by omega) l' h1 h2
      omega

theorem allWin_mod3 (r : ℕ) (hr : r < 3) : AllWin (fun t => decide (t % 3 = r)) := by
  intro m
  unfold Win
  simp only [ne_eq, decide_eq_decide]
  omega

/-- **Counting mod 3 needs 2.5 n - 5 gates over all two-input gates.** -/
theorem mod3_floor (n r s : ℕ) (hr : r < 3)
    (h : HasBinarySize n (fun x => decide (cnt x % 3 = r)) s) : 5 * n ≤ 2 * s + 10 := by
  by_cases hn : n < 3
  · omega
  obtain ⟨l, hnet, hcomp, hlen⟩ := of_size h
  have := floor ((n - 3) / 2) _ (allWin_mod3 r hr) n (by omega) l hnet hcomp
  omega

/-- The same with the count written as the number of true inputs. -/
theorem mod3_floor' (n r s : ℕ) (hr : r < 3)
    (h : HasBinarySize n
      (fun x => decide ((Finset.univ.filter (fun i => x i = true)).card % 3 = r)) s) :
    5 * n ≤ 2 * s + 10 := by
  apply mod3_floor n r s hr
  have e : (fun x : Fin n → Bool => decide (cnt x % 3 = r)) =
      fun x => decide ((Finset.univ.filter (fun i => x i = true)).card % 3 = r) := by
    funext x; rw [cnt_eq_card]
  rw [e]; exact h

end Mod3Floor

#print axioms Mod3Floor.mod3_floor'

-- End of counting-mod-3/lean/Mod3.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_0f76ee98
