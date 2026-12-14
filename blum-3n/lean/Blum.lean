import Mathlib

/-
  blum-3n/lean/Blum.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_1e5d279d.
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
# The net toolkit (from the folder counting-mod-3), for Blum's 3n - 3 floor

Circuits as lists of nodes: a node is an operation with two source functions and a rank. A source must be
trivial (a constant, an input or its negation) or equal up to negation to a node of smaller rank.
Restricting inputs keeps the list; nodes that became trivial or equal up to negation to a node of smaller
rank are erased one at a time. Nothing is rewired.
-/

namespace Blum3n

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
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_1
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

private theorem wm__gh_jkivilin_1e5d279d_1 : True := trivial

theorem of_size {f : Fn n} {s : ℕ} (h : HasBinarySize n f s) :
    ∃ l : List (Node n), Net l ∧ Computes l f ∧ l.length ≤ s := by
  obtain ⟨C, hs, hC⟩ := h
  obtain ⟨l, hnet, hlen, -, hav⟩ := toNet (n := n) C.gates
  refine ⟨l, hnet, ⟨C.gates.length, ?_⟩, by rw [hlen]; exact hs⟩
  have : f = wf C.gates C.output := funext fun x => (hC x).symm
  rw [this]; exact hav _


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
  unfold Node.pullc
  rw [dif_pos h]
  exact ⟨Or.inl ⟨false, rfl⟩, Or.inl ⟨false, rfl⟩⟩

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
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_2
  obtain ⟨d, hd⟩ := hg
  refine ⟨xor d b, funext fun y => ?_⟩
  have h : g (σ y) = d := congrFun hd y
  show xor (g (σ y)) b = xor d b
  rw [h]

private theorem wm__gh_jkivilin_1e5d279d_2 : True := trivial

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


def KillAt (N : Node n) (p : Fin n) : Prop :=
  (Lit p N.u ∧ ∃ t c, ∀ s, N.op t s = c) ∨ (Lit p N.w ∧ ∃ t c, ∀ s, N.op s t = c)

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

def KillBy (H C : Node n) : Prop :=
  (Twin C.fn H.u ∧ ∃ t c, ∀ s, H.op t s = c) ∨ (Twin C.fn H.w ∧ ∃ t c, ∀ s, H.op s t = c)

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
      show H.op (H.u x) (H.w x) = _
      rw [hγ, hb]; beta_reduce
      generalize C.fn x = t; generalize H.u x = s
      cases t <;> cases s <;> cases b <;> cases γ <;> rfl
  · exfalso
    rcases hu with hb | hb
    · exact hk (Or.inl ⟨hb, hL⟩)
    · exact hk (Or.inr ⟨hb, hR'⟩)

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
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_3
  unfold surg
  rw [List.countP_cons, List.countP_cons, List.countP_map]
  simp only [Function.comp] at e1 e2 ⊢
  omega

open Classical in
noncomputable def lv (s : Fn n) : ℕ := if ∃ p, Lit p s then 1 else 0

private theorem wm__gh_jkivilin_1e5d279d_3 : True := trivial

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




/-! ### Two inputs: where the values of the nodes differ -/

section agree

variable {n : ℕ}

/-- A node with different values on two inputs reads a variable on which they differ, or uses a node of
smaller rank with different values. -/
theorem diff_source {l : List (Node n)} (hl : Net l) {nd : Node n} (hnd : nd ∈ l) {z z' : Fin n → Bool}
    (h : nd.fn z ≠ nd.fn z') :
    (∃ p, Reads nd p ∧ z p ≠ z' p) ∨ ∃ Y ∈ l, Uses nd Y ∧ Y.rk < nd.rk ∧ Y.fn z ≠ Y.fn z' := by
  have aux : ∀ s : Fn n, Avail l nd.rk s → s z ≠ s z' →
      (∃ p, Lit p s ∧ z p ≠ z' p) ∨ ∃ Y ∈ l, Twin Y.fn s ∧ Y.rk < nd.rk ∧ Y.fn z ≠ Y.fn z' := by
    rintro s ((⟨c, rfl⟩ | ⟨p, c, rfl⟩) | ⟨Y, hY, hYr, b, rfl⟩) hs
    · exact absurd rfl hs
    · refine Or.inl ⟨p, ⟨c, rfl⟩, fun hp => hs ?_⟩
      show xor (z p) c = xor (z' p) c
      rw [hp]
    · refine Or.inr ⟨Y, hY, ⟨b, rfl⟩, hYr, fun hY' => hs ?_⟩
      show xor (Y.fn z) b = xor (Y.fn z') b
      rw [hY']
  by_cases hu : nd.u z = nd.u z'
  · by_cases hw : nd.w z = nd.w z'
    · exfalso
      apply h
      show nd.op (nd.u z) (nd.w z) = nd.op (nd.u z') (nd.w z')
      rw [hu, hw]
    · rcases aux _ (hl.2 nd hnd).2 hw with ⟨p, hp, hz⟩ | ⟨Y, hY, ht, hr, hd⟩
      · exact Or.inl ⟨p, Or.inr hp, hz⟩
      · exact Or.inr ⟨Y, hY, Or.inr ht, hr, hd⟩
  · rcases aux _ (hl.2 nd hnd).1 hu with ⟨p, hp, hz⟩ | ⟨Y, hY, ht, hr, hd⟩
    · exact Or.inl ⟨p, Or.inl hp, hz⟩
    · exact Or.inr ⟨Y, hY, Or.inl ht, hr, hd⟩

/-- If the readers of the variables that differ agree, or lie at rank `r` or above, then all nodes below
rank `r` agree. -/
theorem below_agree {l : List (Node n)} (hl : Net l) {z z' : Fin n → Bool} (r : ℕ)
    (h : ∀ nd ∈ l, ∀ p, Reads nd p → z p ≠ z' p → nd.fn z = nd.fn z' ∨ r ≤ nd.rk) :
    ∀ nd ∈ l, nd.rk < r → nd.fn z = nd.fn z' := by
  have key : ∀ t, ∀ nd ∈ l, nd.rk < t → nd.rk < r → nd.fn z = nd.fn z' := by
    intro t
    induction t with
    | zero => intro nd _ h0; omega
    | succ t ih =>
      intro nd hnd ht hr
      by_contra hne
      rcases diff_source hl hnd hne with ⟨p, hp, hz⟩ | ⟨Y, hY, -, hYr, hd⟩
      · rcases h nd hnd p hp hz with h1 | h1
        · exact hne h1
        · omega
      · exact hd (ih Y hY (by omega) (by omega))
  intro nd hnd hr
  exact key (nd.rk + 1) nd hnd (by omega) hr

theorem agree_all {l : List (Node n)} (hl : Net l) {z z' : Fin n → Bool}
    (h : ∀ nd ∈ l, ∀ p, Reads nd p → z p ≠ z' p → nd.fn z = nd.fn z') :
    ∀ nd ∈ l, nd.fn z = nd.fn z' := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ nd ∈ l, nd.rk < r := by
    refine ⟨(l.map Node.rk).sum + 1, fun nd hnd => ?_⟩
    have := List.single_le_sum (l := l.map Node.rk) (fun _ _ => Nat.zero_le _) nd.rk
      (List.mem_map.2 ⟨nd, hnd, rfl⟩)
    omega
  intro nd hnd
  exact below_agree hl r (fun a ha p hp hz => Or.inl (h a ha p hp hz)) nd hnd (hr nd hnd)

/-- A source of a node agrees if the variables that differ are read only at its rank or above, and the
source is no literal of such a variable. -/
theorem src_agree {l : List (Node n)} (hl : Net l) {z z' : Fin n → Bool} {r : ℕ} {s : Fn n}
    (hs : Avail l r s)
    (h : ∀ nd ∈ l, ∀ p, Reads nd p → z p ≠ z' p → nd.fn z = nd.fn z' ∨ r ≤ nd.rk)
    (hlit : ∀ p, Lit p s → z p = z' p) : s z = s z' := by
  rcases hs with (⟨c, rfl⟩ | ⟨p, c, rfl⟩) | ⟨Y, hY, hYr, b, rfl⟩
  · rfl
  · show xor (z p) c = xor (z' p) c
    rw [hlit p ⟨c, rfl⟩]
  · show xor (Y.fn z) b = xor (Y.fn z') b
    rw [below_agree hl r h Y hY hYr]

theorem out_node {l : List (Node n)} {g : Fn n} (hc : Computes l g) (hnt : ¬ Triv g) :
    ∃ R ∈ l, Twin R.fn g := by
  obtain ⟨r, h | ⟨R, hR, -, ht⟩⟩ := hc
  · exact absurd h hnt
  · exact ⟨R, hR, ht⟩

theorem twin_agree {g h : Fn n} (ht : Twin g h) {z z' : Fin n → Bool} (hg : g z = g z') : h z = h z' := by
  obtain ⟨b, rfl⟩ := ht
  show xor (g z) b = xor (g z') b
  rw [hg]

end agree

/-! ### The selector and its classes -/

/-- Data variables `x i`, and the values of the other variables for given addresses and `p`, `q`, `r`. -/
structure Sel (N : ℕ) (ι : Type) where
  x : ι → Fin N
  ctl : ι → ι → ι → Bool → Bool → Bool → Fin N → Bool
  hx : Function.Injective x

/-- Blum's function on the three addressed data bits. -/
def bval (p q r xa xb xc : Bool) : Bool :=
  (q && ((xa && xb) || (p && (xb && xor xc r)))) || (!q && xor xa xb)

section sel

variable {N : ℕ} {ι : Type}

/-- The input has the addresses `a`, `b`, `c` and the bits `p`, `q`, `r`. -/
def Sel.At (sel : Sel N ι) (a b c : ι) (p q r : Bool) (w : Fin N → Bool) : Prop :=
  ∀ v, (∀ i, v ≠ sel.x i) → w v = sel.ctl a b c p q r v

/-- The functions that agree with the selector when all three addresses are in `S`. -/
def Sel.F (sel : Sel N ι) (S : Finset ι) (g : Fn N) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ p q r w, sel.At a b c p q r w →
    g w = bval p q r (w (sel.x a)) (w (sel.x b)) (w (sel.x c))

open Classical in
/-- The input with given addresses, bits and data. -/
noncomputable def Sel.pt (sel : Sel N ι) (a b c : ι) (p q r : Bool) (d : ι → Bool) : Fin N → Bool :=
  fun v => if h : ∃ i, v = sel.x i then d h.choose else sel.ctl a b c p q r v

theorem Sel.pt_x (sel : Sel N ι) (a b c : ι) (p q r : Bool) (d : ι → Bool) (i : ι) :
    sel.pt a b c p q r d (sel.x i) = d i := by
  have h : ∃ i', sel.x i = sel.x i' := ⟨i, rfl⟩
  unfold Sel.pt
  rw [dif_pos h]
  exact congrArg d (sel.hx h.choose_spec).symm

theorem Sel.pt_at (sel : Sel N ι) (a b c : ι) (p q r : Bool) (d : ι → Bool) :
    sel.At a b c p q r (sel.pt a b c p q r d) := by
  intro v hv
  unfold Sel.pt
  rw [dif_neg (fun ⟨i, hi⟩ => hv i hi)]

theorem Sel.pt_diff (sel : Sel N ι) (a b c : ι) (p q r : Bool) (d d' : ι → Bool) (v : Fin N)
    (h : sel.pt a b c p q r d v ≠ sel.pt a b c p q r d' v) : ∃ i, v = sel.x i ∧ d i ≠ d' i := by
  by_cases hv : ∃ i, v = sel.x i
  · obtain ⟨i, rfl⟩ := hv
    rw [Sel.pt_x, Sel.pt_x] at h
    exact ⟨i, rfl, h⟩
  · exfalso
    apply h
    unfold Sel.pt
    rw [dif_neg hv, dif_neg hv]

theorem Sel.F_mk {sel : Sel N ι} {S : Finset ι} {g : Fn N} (hF : sel.F S g) {a b c : ι} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (p q r : Bool) (d : ι → Bool) :
    g (sel.pt a b c p q r d) = bval p q r (d a) (d b) (d c) := by
  rw [hF a ha b hb c hc p q r _ (sel.pt_at a b c p q r d), Sel.pt_x, Sel.pt_x, Sel.pt_x]

/-- Replacing `x i` by any function leaves the class of `S` without `i`. -/
theorem Sel.F_restrict [DecidableEq ι] {sel : Sel N ι} {S : Finset ι} {g : Fn N} (hF : sel.F S g) (i : ι)
    (φ : Fn N) : sel.F (S.erase i) (fun z => g (Function.update z (sel.x i) (φ z))) := by
  intro a ha b hb c hc p q r w hw
  have hne : ∀ m, m ∈ S.erase i → Function.update w (sel.x i) (φ w) (sel.x m) = w (sel.x m) := by
    intro m hm
    rw [Function.update_of_ne]
    exact fun h => (Finset.mem_erase.1 hm).1 (sel.hx h)
  have hat : sel.At a b c p q r (Function.update w (sel.x i) (φ w)) := by
    intro v hv
    rw [Function.update_of_ne (hv i)]
    exact hw v hv
  show g (Function.update w (sel.x i) (φ w)) = _
  rw [hF a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc)
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_4
    p q r _ hat, hne a ha, hne b hb, hne c hc]

private theorem wm__gh_jkivilin_1e5d279d_4 : True := trivial

theorem Sel.F_mono {sel : Sel N ι} {S S' : Finset ι} {g : Fn N} (hF : sel.F S g) (h : S' ⊆ S) :
    sel.F S' g := fun a ha b hb c hc => hF a (h ha) b (h hb) c (h hc)

theorem Sel.nonconst {sel : Sel N ι} {S : Finset ι} {g : Fn N} (hF : sel.F S g) {i : ι} (hi : i ∈ S) :
    ¬ ∃ c, g = fun _ => c := by
  rintro ⟨c, rfl⟩
  have h0 := Sel.F_mk hF hi hi hi false true false (fun _ => false)
  have h1 := Sel.F_mk hF hi hi hi false true false (fun _ => true)
  simp [bval] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem Sel.nontriv {sel : Sel N ι} {S : Finset ι} {g : Fn N} (hF : sel.F S g) {i : ι} (hi : i ∈ S) :
    ¬ Triv g := by
  rintro (h | ⟨v, b, rfl⟩)
  · exact Sel.nonconst hF hi h
  · by_cases hv : ∃ m, v = sel.x m
    · obtain ⟨m, rfl⟩ := hv
      have h0 := Sel.F_mk hF hi hi hi false false false (fun _ => false)
      have h1 := Sel.F_mk hF hi hi hi false false false (fun _ => true)
      simp only [Sel.pt_x] at h0 h1
      revert h0 h1
      cases b <;> simp [bval]
    · have h0 := Sel.F_mk hF hi hi hi false true false (fun _ => false)
      have h1 := Sel.F_mk hF hi hi hi false true false (fun _ => true)
      have e : sel.pt i i i false true false (fun _ => false) v = sel.pt i i i false true false (fun _ => true) v := by
        unfold Sel.pt
        rw [dif_neg hv, dif_neg hv]
      simp only [e] at h0
      rw [h0] at h1
      simp [bval] at h1

end sel



/-! ### The last case: every data bit of `S` has one reader, which it can kill and which has one user -/

section hard

variable {N : ℕ} {ι : Type} [DecidableEq ι]

structure Hard (sel : Sel N ι) (S : Finset ι) (l : List (Node N)) where
  G : ι → Node N
  Q : ι → Node N
  κ : ι → Bool
  h : ι → Fn N
  hG : ∀ i ∈ S, G i ∈ l
  hR : ∀ i ∈ S, ∀ nd ∈ l, Reads nd (sel.x i) → nd = G i
  kill : ∀ i ∈ S, ∀ z z' : Fin N → Bool, z (sel.x i) = κ i → z' (sel.x i) = κ i → (G i).fn z = (G i).fn z'
  hh : ∀ i ∈ S, Avail l (G i).rk (h i)
  hh2 : ∀ i ∈ S, ∀ z z' : Fin N → Bool, h i z = h i z' → z (sel.x i) = z' (sel.x i) →
    (G i).fn z = (G i).fn z'
  hh3 : ∀ i ∈ S, ∃ v, ∀ z z' : Fin N → Bool, h i z = v → h i z' = v → (G i).fn z = (G i).fn z'
  hhr : ∀ i ∈ S, ∀ p, Lit p (h i) → Reads (G i) p ∧ p ≠ sel.x i
  hQ : ∀ i ∈ S, Q i ∈ l ∧ Uses (Q i) (G i)
  hQu : ∀ i ∈ S, ∀ a ∈ l, Uses a (G i) → a = Q i

variable {sel : Sel N ι} {S : Finset ι} {l : List (Node N)} {g : Fn N}

/-- Data that kills every reader, except at `j`, where the bit is `b`. -/
def Hard.dk (hd : Hard sel S l) (j : ι) (b : Bool) : ι → Bool := fun m => if m = j then b else hd.κ m

theorem Hard.G_inj (hd : Hard sel S l) (hmin : Min l g) (hF : sel.F S g) {i j : ι} (hi : i ∈ S)
    (hj : j ∈ S) (h : hd.G i = hd.G j) : i = j := by
  by_contra hij
  obtain ⟨R, hRl, hRt⟩ := out_node hmin.2.1 (Sel.nontriv hF hi)
  have h0 := Sel.F_mk hF hj hj hj false true false (hd.dk j false)
  have h1 := Sel.F_mk hF hj hj hj false true false (hd.dk j true)
  have hag := agree_all hmin.1 (z := sel.pt j j j false true false (hd.dk j false))
    (z' := sel.pt j j j false true false (hd.dk j true)) (by
      intro nd hnd p hp hz
      obtain ⟨m, rfl, hm⟩ := sel.pt_diff _ _ _ _ _ _ _ _ _ hz
      have hmj : m = j := by
        by_contra hne
        exact hm (by simp [Hard.dk, hne])
      subst hmj
      rw [hd.hR m hj nd hnd hp, ← h]
      apply hd.kill i hi <;> simp [Sel.pt_x, Hard.dk, hij])
  have := twin_agree hRt (hag R hRl)
  rw [h0, h1] at this
  simp [bval, Hard.dk] at this

/-- The output is no reader. -/
theorem Hard.out_ne (hd : Hard sel S l) (hmin : Min l g) (hF : sel.F S g) (hs : 2 ≤ S.card) {R : Node N}
    (hRl : R ∈ l) (hRt : Twin R.fn g) {m : ι} (hm : m ∈ S) : R ≠ hd.G m := by
  intro hRm
  obtain ⟨i, hi, him⟩ : ∃ i ∈ S, i ≠ m := by
    by_contra hno
    push_neg at hno
    have : S ⊆ {m} := fun i hi => Finset.mem_singleton.2 (hno i hi)
    have := Finset.card_le_card this
    simp at this
    omega
  have h0 := Sel.F_mk hF hi hi hi false true false (hd.dk i false)
  have h1 := Sel.F_mk hF hi hi hi false true false (hd.dk i true)
  have hag : (hd.G m).fn (sel.pt i i i false true false (hd.dk i false)) =
      (hd.G m).fn (sel.pt i i i false true false (hd.dk i true)) := by
    apply hd.kill m hm <;> simp [Sel.pt_x, Hard.dk, Ne.symm him]
  rw [← hRm] at hag
  have := twin_agree hRt hag
  rw [h0, h1] at this
  simp [bval, Hard.dk] at this

/-- Live nodes: the output, and every node that is no reader and is used by a live node. -/
inductive Live (S : Finset ι) (l : List (Node N)) (G : ι → Node N) (R : Node N) : Node N → Prop
  | out : Live S l G R R
  | step {X Y : Node N} : Live S l G R X → Y ∈ l → Uses X Y → (∀ i ∈ S, Y ≠ G i) → Live S l G R Y

theorem Live.mem {G : ι → Node N} {R X : Node N} (hRl : R ∈ l) (h : Live S l G R X) : X ∈ l := by
  cases h with
  | out => exact hRl
  | step _ hY _ _ => exact hY

theorem Live.notG {G : ι → Node N} {R X : Node N} (hR : ∀ i ∈ S, R ≠ G i) (h : Live S l G R X) :
    ∀ i ∈ S, X ≠ G i := by
  cases h with
  | out => exact hR
  | step _ _ _ hn => exact hn

theorem Live.user {G : ι → Node N} {R X : Node N} (h : Live S l G R X) :
    X = R ∨ ∃ X', Live S l G R X' ∧ Uses X' X := by
  cases h with
  | out => exact Or.inl rfl
  | step hX _ hu _ => exact Or.inr ⟨_, hX, hu⟩

/-- The user of every reader is live. -/
theorem Hard.Q_live (hd : Hard sel S l) (hmin : Min l g) (hF : sel.F S g) (hs : 2 ≤ S.card) {R : Node N}
    (hRl : R ∈ l) (hRt : Twin R.fn g) {i : ι} (hi : i ∈ S) : Live S l hd.G R (hd.Q i) := by
  have h0 := Sel.F_mk hF hi hi hi false true false (hd.dk i false)
  have h1 := Sel.F_mk hF hi hi hi false true false (hd.dk i true)
  have key : ∀ r, ∀ X ∈ l, X.rk < r →
      X.fn (sel.pt i i i false true false (hd.dk i false)) ≠
        X.fn (sel.pt i i i false true false (hd.dk i true)) →
      X = hd.G i ∨ (Live S l hd.G R X → Live S l hd.G R (hd.Q i)) := by
    intro r
    induction r with
    | zero => intro X _ h; omega
    | succ r ih =>
      intro X hX hr hne
      rcases diff_source hmin.1 hX hne with ⟨p, hp, hz⟩ | ⟨Y, hY, hu, hYr, hdiff⟩
      · obtain ⟨m, rfl, hm⟩ := sel.pt_diff _ _ _ _ _ _ _ _ _ hz
        have hmi : m = i := by
          by_contra hne'
          exact hm (by simp [Hard.dk, hne'])
        subst hmi
        exact Or.inl (hd.hR m hi X hX hp)
      · by_cases hYi : Y = hd.G i
        · right
          intro hXl
          rw [hYi] at hu
          rw [← hd.hQu i hi X hX hu]
          exact hXl
        · rcases ih Y hY (by omega) hdiff with hYG | hYL
          · exact absurd hYG hYi
          · right
            intro hXl
            apply hYL
            refine Live.step hXl hY hu ?_
            intro m hm hYm
            by_cases hmi : m = i
            · subst hmi
              exact hYi hYm
            · apply hdiff
              rw [hYm]
              apply hd.kill m hm <;> simp [Sel.pt_x, Hard.dk, hmi]
  have hRd : R.fn (sel.pt i i i false true false (hd.dk i false)) ≠
      R.fn (sel.pt i i i false true false (hd.dk i true)) := by
    intro h
    have := twin_agree hRt h
    rw [h0, h1] at this
    simp [bval, Hard.dk] at this
  rcases key (R.rk + 1) R hRl (by omega) hRd with h | h
  · exact absurd h (hd.out_ne hmin hF hs hRl hRt hi)
  · exact h Live.out

end hard



/-! ### The count of the last case -/

section count

open Classical

variable {N : ℕ} {ι : Type} [DecidableEq ι] {sel : Sel N ι} {S : Finset ι} {l : List (Node N)} {g : Fn N}

theorem used_le_two {n : ℕ} {l : List (Node n)} {f : Fn n} (hmin : Min l f) (X : Node n) :
    (l.toFinset.filter (fun Y => Uses X Y)).card ≤ 2 := by
  have h1 : ∀ s : Fn n, (l.toFinset.filter (fun Y : Node n => Twin Y.fn s)).card ≤ 1 := by
    intro s
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter, List.mem_toFinset] at ha hb
    exact hmin.twin_eq ha.1 hb.1 (ha.2.trans hb.2.symm)
  have h2 : l.toFinset.filter (fun Y => Uses X Y) =
      l.toFinset.filter (fun Y : Node n => Twin Y.fn X.u) ∪
        l.toFinset.filter (fun Y : Node n => Twin Y.fn X.w) := by
    ext Y
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    unfold Uses
    tauto
  rw [h2]
  have := h1 X.u
  have := h1 X.w
  exact le_trans (Finset.card_union_le _ _) (by omega)

/-- The live nodes. -/
noncomputable def Hard.Hs (hd : Hard sel S l) (R : Node N) : Finset (Node N) :=
  l.toFinset.filter (fun X => Live S l hd.G R X)

/-- The live nodes that do not have exactly one live user. -/
noncomputable def Hard.Zs (hd : Hard sel S l) (R : Node N) : Finset (Node N) :=
  (hd.Hs R).filter (fun Y => ((hd.Hs R).filter (fun X => Uses X Y)).card ≠ 1)

theorem Hard.mem_Hs (hd : Hard sel S l) {R X : Node N} (hRl : R ∈ l) :
    X ∈ hd.Hs R ↔ Live S l hd.G R X := by
  unfold Hard.Hs
  rw [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.mem hRl, h⟩⟩

theorem Hard.count (hd : Hard sel S l) (hmin : Min l g) (hF : sel.F S g) (hs : 2 ≤ S.card) {R : Node N}
    (hRl : R ∈ l) (hRt : Twin R.fn g) : 2 * S.card + (hd.Zs R).card ≤ l.length + 2 := by
  have hnotG : ∀ X ∈ hd.Hs R, ∀ i ∈ S, X ≠ hd.G i := fun X hX =>
    Live.notG (fun i hi => hd.out_ne hmin hF hs hRl hRt hi) ((hd.mem_Hs hRl).1 hX)
  have hRH : R ∈ hd.Hs R := (hd.mem_Hs hRl).2 Live.out
  have hQH : ∀ i ∈ S, hd.Q i ∈ hd.Hs R := fun i hi =>
    (hd.mem_Hs hRl).2 (hd.Q_live hmin hF hs hRl hRt hi)
  have hinj : Set.InjOn hd.G (S : Set ι) := fun i hi j hj h =>
    hd.G_inj hmin hF (Finset.mem_coe.1 hi) (Finset.mem_coe.1 hj) h
  -- the readers and the live nodes are different nodes of the net
  have c1 : (hd.Hs R).card + S.card ≤ l.length := by
    have hdisj : Disjoint (hd.Hs R) (S.image hd.G) := by
      rw [Finset.disjoint_left]
      intro X hX hX'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hX'
      exact hnotG _ hX i hi rfl
    have hsub : hd.Hs R ∪ S.image hd.G ⊆ l.toFinset := by
      intro X hX
      rcases Finset.mem_union.1 hX with h | h
      · exact (Finset.mem_filter.1 h).1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        exact List.mem_toFinset.2 (hd.hG i hi)
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj] at this
    exact le_trans this (List.toFinset_card_le l)
  -- the live edges, counted at their tails
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_5
  have c2 : (hd.Hs R).card + (hd.Zs R).card ≤
      ∑ Y ∈ hd.Hs R, ((hd.Hs R).filter (fun X => Uses X Y)).card + 2 := by
    have hterm : ∀ Y ∈ hd.Hs R,
        (1 + if ((hd.Hs R).filter (fun X => Uses X Y)).card ≠ 1 then 1 else 0) ≤
          ((hd.Hs R).filter (fun X => Uses X Y)).card + if Y = R then 2 else 0 := by
      intro Y hY
      by_cases hc : ((hd.Hs R).filter (fun X => Uses X Y)).card = 1
      · simp [hc]
      · rw [if_pos hc]
        by_cases hYR : Y = R
        · rw [if_pos hYR]
          omega
        · rw [if_neg hYR]
          rcases ((hd.mem_Hs hRl).1 hY).user with h | ⟨X', hX', hu⟩
          · exact absurd h hYR
          · have : 0 < ((hd.Hs R).filter (fun X => Uses X Y)).card :=
              Finset.card_pos.2 ⟨X', Finset.mem_filter.2 ⟨(hd.mem_Hs hRl).2 hX', hu⟩⟩
            omega
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_ite_eq' (hd.Hs R) R (fun _ => 2), if_pos hRH] at h1
    have h2 : ∑ Y ∈ hd.Hs R, (if ((hd.Hs R).filter (fun X => Uses X Y)).card ≠ 1 then 1 else 0) =
        (hd.Zs R).card := by
      unfold Hard.Zs
      rw [Finset.card_filter]
    rw [h2] at h1
    exact h1
  -- the same edges, counted at their heads
  have c3 : ∑ X ∈ hd.Hs R, ((hd.Hs R).filter (fun Y => Uses X Y)).card + S.card ≤ 2 * (hd.Hs R).card := by
    have hS : S.card = ∑ X ∈ hd.Hs R, (S.filter (fun i => hd.Q i = X)).card :=
      Finset.card_eq_sum_card_fiberwise hQH
    rw [hS, ← Finset.sum_add_distrib]
    have hterm : ∀ X ∈ hd.Hs R,
        ((hd.Hs R).filter (fun Y => Uses X Y)).card + (S.filter (fun i => hd.Q i = X)).card ≤ 2 := by
      intro X _
      have hdisj : Disjoint ((hd.Hs R).filter (fun Y => Uses X Y))
          ((S.filter (fun i => hd.Q i = X)).image hd.G) := by
        rw [Finset.disjoint_left]
        intro Y hY hY'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hY'
        exact hnotG _ (Finset.mem_filter.1 hY).1 i (Finset.mem_filter.1 hi).1 rfl
      have hsub : (hd.Hs R).filter (fun Y => Uses X Y) ∪ (S.filter (fun i => hd.Q i = X)).image hd.G ⊆
          l.toFinset.filter (fun Y => Uses X Y) := by
        intro Y hY
        rcases Finset.mem_union.1 hY with h | h
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
          obtain ⟨hiS, hiQ⟩ := Finset.mem_filter.1 hi
          refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 (hd.hG i hiS), ?_⟩
          rw [← hiQ]
          exact (hd.hQ i hiS).2
      have hinj' : Set.InjOn hd.G ((S.filter (fun i => hd.Q i = X) : Finset ι) : Set ι) :=
        fun i hi j hj h => hinj (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1)
          (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1) h
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj'] at this
      exact le_trans this (used_le_two hmin X)
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_const, smul_eq_mul] at this
    omega
  have c4 : ∑ Y ∈ hd.Hs R, ((hd.Hs R).filter (fun X => Uses X Y)).card =
      ∑ X ∈ hd.Hs R, ((hd.Hs R).filter (fun Y => Uses X Y)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  omega

/-! ### Chains of live nodes with one live user -/

/-- `Y'` is the only live user of the live node `Y`. -/
def Hard.Stp (hd : Hard sel S l) (R : Node N) (Y Y' : Node N) : Prop :=
  Live S l hd.G R Y ∧ Live S l hd.G R Y' ∧ Uses Y' Y ∧ ∀ X, Live S l hd.G R X → Uses X Y → X = Y'

private theorem wm__gh_jkivilin_1e5d279d_5 : True := trivial

theorem Hard.stp_unique (hd : Hard sel S l) (R : Node N) : Relator.RightUnique (hd.Stp R) :=
  fun _ _ _ h1 h2 => (h1.2.2.2 _ h2.2.1 h2.2.2.1).symm

theorem Hard.stp_rk (hd : Hard sel S l) (hmin : Min l g) {R : Node N} (hRl : R ∈ l) {Y Y' : Node N}
    (h : hd.Stp R Y Y') : Y.rk < Y'.rk :=
  hmin.uses_rk (h.2.1.mem hRl) (h.1.mem hRl) h.2.2.1

theorem Hard.ch_rk (hd : Hard sel S l) (hmin : Min l g) {R : Node N} (hRl : R ∈ l) {Y C : Node N}
    (h : Relation.ReflTransGen (hd.Stp R) Y C) : Y = C ∨ Y.rk < C.rk := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hst ih =>
    have := hd.stp_rk hmin hRl hst
    rcases ih with rfl | h
    · exact Or.inr this
    · exact Or.inr (by omega)

theorem Hard.ch_live (hd : Hard sel S l) {R : Node N} {Y C : Node N} (hY : Live S l hd.G R Y)
    (h : Relation.ReflTransGen (hd.Stp R) Y C) : Live S l hd.G R C := by
  induction h with
  | refl => exact hY
  | tail _ hst _ => exact hst.2.1

/-- A member of `Zs` has no step. -/
theorem Hard.Zs_end (hd : Hard sel S l) {R : Node N} (hRl : R ∈ l) {c c' : Node N} (hc : c ∈ hd.Zs R)
    (h : hd.Stp R c c') : False := by
  apply (Finset.mem_filter.1 hc).2
  rw [Finset.card_eq_one]
  refine ⟨c', ?_⟩
  ext X
  rw [Finset.mem_filter, Finset.mem_singleton, hd.mem_Hs hRl]
  constructor
  · rintro ⟨h1, h2⟩
    exact h.2.2.2 X h1 h2
  · rintro rfl
    exact ⟨h.2.1, h.2.2.1⟩

/-- Every live node has a root. -/
theorem Hard.root (hd : Hard sel S l) (hmin : Min l g) {R : Node N} (hRl : R ∈ l) :
    ∀ k : ℕ, ∀ Y, Live S l hd.G R Y → (l.map Node.rk).sum ≤ Y.rk + k →
      ∃ c ∈ hd.Zs R, Relation.ReflTransGen (hd.Stp R) Y c := by
  intro k
  induction k with
  | zero =>
    intro Y hY hk
    by_cases hZ : Y ∈ hd.Zs R
    · exact ⟨Y, hZ, Relation.ReflTransGen.refl⟩
    · exfalso
      have hc : ((hd.Hs R).filter (fun X => Uses X Y)).card = 1 := by
        by_contra hne
        exact hZ (Finset.mem_filter.2 ⟨(hd.mem_Hs hRl).2 hY, hne⟩)
      obtain ⟨Y', hY'⟩ := Finset.card_eq_one.1 hc
      have hm : Y' ∈ (hd.Hs R).filter (fun X => Uses X Y) := by rw [hY']; exact Finset.mem_singleton_self _
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
      have hY'l := ((hd.mem_Hs hRl).1 h1).mem hRl
      have hrk := hmin.uses_rk hY'l (hY.mem hRl) h2
      have := List.single_le_sum (l := l.map Node.rk) (fun _ _ => Nat.zero_le _) Y'.rk
        (List.mem_map.2 ⟨Y', hY'l, rfl⟩)
      omega
  | succ k ih =>
    intro Y hY hk
    by_cases hZ : Y ∈ hd.Zs R
    · exact ⟨Y, hZ, Relation.ReflTransGen.refl⟩
    · have hc : ((hd.Hs R).filter (fun X => Uses X Y)).card = 1 := by
        by_contra hne
        exact hZ (Finset.mem_filter.2 ⟨(hd.mem_Hs hRl).2 hY, hne⟩)
      obtain ⟨Y', hY'⟩ := Finset.card_eq_one.1 hc
      have hm : Y' ∈ (hd.Hs R).filter (fun X => Uses X Y) := by rw [hY']; exact Finset.mem_singleton_self _
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
      have hY'L := (hd.mem_Hs hRl).1 h1
      have hrk := hmin.uses_rk (hY'L.mem hRl) (hY.mem hRl) h2
      have hst : hd.Stp R Y Y' := by
        refine ⟨hY, hY'L, h2, fun X hX hu => ?_⟩
        have : X ∈ (hd.Hs R).filter (fun X => Uses X Y) :=
          Finset.mem_filter.2 ⟨(hd.mem_Hs hRl).2 hX, hu⟩
        rw [hY'] at this
        exact Finset.mem_singleton.1 this
      obtain ⟨c, hc1, hc2⟩ := ih Y' hY'L (by omega)
      exact ⟨c, hc1, Relation.ReflTransGen.head hst hc2⟩

end count



/-! ### Chains that meet: what flows through the meeting node -/

section flow

variable {N : ℕ} {ι : Type} [DecidableEq ι] {sel : Sel N ι} {S : Finset ι} {l : List (Node N)} {g : Fn N}

/-- The output has the largest rank in a least net. -/
theorem Min.out_top {n : ℕ} {l : List (Node n)} {f : Fn n} (h : Min l f) {R : Node n} (hR : R ∈ l)
    (hRt : Twin R.fn f) : ∀ a ∈ l, a.rk ≤ R.rk := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image l.toFinset Node.rk ⟨R, List.mem_toFinset.2 hR⟩
  rw [List.mem_toFinset] at hT
  rcases h.succ hT with ht | ⟨a, ha, har, -⟩
  · have : T = R := h.twin_eq hT hR (ht.trans hRt.symm)
    subst this
    intro a ha
    exact hmax a (List.mem_toFinset.2 ha)
  · have := hmax a (List.mem_toFinset.2 ha)
    omega

/-- A live edge. -/
def Hard.Edg (hd : Hard sel S l) (R : Node N) (Y X : Node N) : Prop :=
  Live S l hd.G R Y ∧ Live S l hd.G R X ∧ Uses X Y

theorem Hard.ch_hr (hd : Hard sel S l) {R a b : Node N} (h : Relation.ReflTransGen (hd.Stp R) a b) :
    Relation.ReflTransGen (hd.Edg R) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail ⟨hst.1, hst.2.1, hst.2.2.1⟩

theorem Hard.hr_rk (hd : Hard sel S l) (hmin : Min l g) {R : Node N} (hRl : R ∈ l) {Y X : Node N}
    (h : Relation.ReflTransGen (hd.Edg R) Y X) : Y.rk ≤ X.rk := by
  induction h with
  | refl => exact le_rfl
  | tail _ hed ih =>
    have := hmin.uses_rk (hed.2.1.mem hRl) (hed.1.mem hRl) hed.2.2
    omega

/-- A live path from a chain stays on the chain, or passes any given node of the chain. -/
theorem Hard.p5 (hd : Hard sel S l) {R v C X : Node N} (hC : Relation.ReflTransGen (hd.Stp R) v C)
    (h : Relation.ReflTransGen (hd.Edg R) v X) :
    Relation.ReflTransGen (hd.Stp R) v X ∨ Relation.ReflTransGen (hd.Edg R) C X := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail _ hed ih =>
    rcases ih with h1 | h1
    · rcases Relation.ReflTransGen.total_of_right_unique (hd.stp_unique R) h1 hC with h2 | h2
      · rcases Relation.ReflTransGen.cases_head h2 with h3 | ⟨Y', hst, -⟩
        · subst h3
          exact Or.inr (Relation.ReflTransGen.single hed)
        · have := hst.2.2.2 _ hed.2.1 hed.2.2
          subst this
          exact Or.inl (h1.tail hst)
      · exact Or.inr ((hd.ch_hr h2).tail hed)
    · exact Or.inr (h1.tail hed)

/-- The live user of a chain node below `C` is the next node of the chain. -/
theorem Hard.chain_next (hd : Hard sel S l) (hmin : Min l g) {R : Node N} (hRl : R ∈ l) {v C Y X : Node N}
    (hY : Relation.ReflTransGen (hd.Stp R) v Y) (hC : Relation.ReflTransGen (hd.Stp R) v C)
    (hr : Y.rk < C.rk) (hX : Live S l hd.G R X) (hu : Uses X Y) :
    Relation.ReflTransGen (hd.Stp R) v X ∧ (X = C ∨ X.rk < C.rk) := by
  rcases Relation.ReflTransGen.total_of_right_unique (hd.stp_unique R) hY hC with h2 | h2
  · rcases Relation.ReflTransGen.cases_head h2 with h3 | ⟨Y', hst, h4⟩
    · subst h3; omega
    · have := hst.2.2.2 _ hX hu
      subst this
      exact ⟨hY.tail hst, hd.ch_rk hmin hRl h4⟩
  · rcases hd.ch_rk hmin hRl h2 with h3 | h3
    · subst h3; omega
    · omega

/-- If the meeting node agrees on two inputs that differ only in `x k`, `x e`, so does the output. -/
theorem Hard.F1 (hd : Hard sel S l) (hmin : Min l g) {R : Node N} (hRl : R ∈ l) (hRt : Twin R.fn g)
    (hRG : ∀ i ∈ S, R ≠ hd.G i) {k e : ι} (hk : k ∈ S) (he : e ∈ S) {C : Node N}
    (hCk : Relation.ReflTransGen (hd.Stp R) (hd.Q k) C) (hCe : Relation.ReflTransGen (hd.Stp R) (hd.Q e) C)
    (hCl : C ∈ l) {z z' : Fin N → Bool} (hv : ∀ v, z v ≠ z' v → v = sel.x k ∨ v = sel.x e)
    (hκ : ∀ m ∈ S, m ≠ k → m ≠ e → z (sel.x m) = hd.κ m ∧ z' (sel.x m) = hd.κ m)
    (hC : C.fn z = C.fn z') : R.fn z = R.fn z' := by
  have inv : ∀ n, ∀ X ∈ l, X.rk < n → Live S l hd.G R X → X.fn z ≠ X.fn z' →
      (Relation.ReflTransGen (hd.Stp R) (hd.Q k) X ∨ Relation.ReflTransGen (hd.Stp R) (hd.Q e) X) ∧
        X.rk < C.rk := by
    intro n
    induction n with
    | zero => intro X _ h; omega
    | succ n ih =>
      intro X hX hr hLX hne
      have hXC : X ≠ C := fun h => hne (h ▸ hC)
      rcases diff_source hmin.1 hX hne with ⟨p, hp, hz⟩ | ⟨Y, hY, hu, hYr, hdiff⟩
      · exfalso
        rcases hv p hz with rfl | rfl
        · exact Live.notG hRG hLX k hk (hd.hR k hk X hX hp)
        · exact Live.notG hRG hLX e he (hd.hR e he X hX hp)
      · by_cases hYk : Y = hd.G k
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_6
        · rw [hYk] at hu
          have hXQ := hd.hQu k hk X hX hu
          rw [hXQ]
          rcases hd.ch_rk hmin hRl hCk with h | h
          · exact absurd (hXQ.trans h) hXC
          · exact ⟨Or.inl Relation.ReflTransGen.refl, h⟩
        · by_cases hYe : Y = hd.G e
          · rw [hYe] at hu
            have hXQ := hd.hQu e he X hX hu
            rw [hXQ]
            rcases hd.ch_rk hmin hRl hCe with h | h
            · exact absurd (hXQ.trans h) hXC
            · exact ⟨Or.inr Relation.ReflTransGen.refl, h⟩
          · have hYG : ∀ m ∈ S, Y ≠ hd.G m := by
              intro m hm hYm
              have hmk : m ≠ k := fun h => hYk (h ▸ hYm)
              have hme : m ≠ e := fun h => hYe (h ▸ hYm)
              apply hdiff
              rw [hYm]
              exact hd.kill m hm _ _ (hκ m hm hmk hme).1 (hκ m hm hmk hme).2
            have hLY : Live S l hd.G R Y := Live.step hLX hY hu hYG
            obtain ⟨hch, hYC⟩ := ih Y hY (by omega) hLY hdiff
            rcases hch with hch | hch
            · obtain ⟨h1, h2⟩ := hd.chain_next hmin hRl hch hCk hYC hLX hu
              rcases h2 with h2 | h2
              · exact absurd h2 hXC
              · exact ⟨Or.inl h1, h2⟩
            · obtain ⟨h1, h2⟩ := hd.chain_next hmin hRl hch hCe hYC hLX hu
              rcases h2 with h2 | h2
              · exact absurd h2 hXC
              · exact ⟨Or.inr h1, h2⟩
  by_contra hR
  have h1 := (inv (R.rk + 1) R hRl (by omega) Live.out hR).2
  have h2 := hmin.out_top hRl hRt C hCl
  omega

/-- If the reader of `x u` agrees on two inputs that differ only in `x u`, `x o`, so do the nodes on the
chain of its user below the meeting node. -/
theorem Hard.F2 (hd : Hard sel S l) (hmin : Min l g) {R : Node N} (hRl : R ∈ l)
    (hRG : ∀ i ∈ S, R ≠ hd.G i) {u o : ι} (hu : u ∈ S) (ho : o ∈ S) {C : Node N}
    (hCo : Relation.ReflTransGen (hd.Stp R) (hd.Q o) C)
    (hCmin : ∀ X, Relation.ReflTransGen (hd.Stp R) (hd.Q u) X →
      Relation.ReflTransGen (hd.Stp R) (hd.Q o) X → C.rk ≤ X.rk)
    {z z' : Fin N → Bool} (hv : ∀ v, z v ≠ z' v → v = sel.x u ∨ v = sel.x o)
    (hκ : ∀ m ∈ S, m ≠ u → m ≠ o → z (sel.x m) = hd.κ m ∧ z' (sel.x m) = hd.κ m)
    (hGu : (hd.G u).fn z = (hd.G u).fn z') (hLQ : Live S l hd.G R (hd.Q u)) {P : Node N}
    (hP : Relation.ReflTransGen (hd.Stp R) (hd.Q u) P) (hPr : P.rk < C.rk) : P.fn z = P.fn z' := by
  have inv : ∀ n, ∀ X ∈ l, X.rk < n → Live S l hd.G R X → X.fn z ≠ X.fn z' →
      Relation.ReflTransGen (hd.Edg R) (hd.Q o) X := by
    intro n
    induction n with
    | zero => intro X _ h; omega
    | succ n ih =>
      intro X hX hr hLX hne
      rcases diff_source hmin.1 hX hne with ⟨p, hp, hz⟩ | ⟨Y, hY, huse, hYr, hdiff⟩
      · exfalso
        rcases hv p hz with rfl | rfl
        · exact Live.notG hRG hLX u hu (hd.hR u hu X hX hp)
        · exact Live.notG hRG hLX o ho (hd.hR o ho X hX hp)
      · by_cases hYu : Y = hd.G u
        · exact absurd (hYu ▸ hGu) hdiff
        · by_cases hYo : Y = hd.G o
          · rw [hYo] at huse
            rw [hd.hQu o ho X hX huse]
          · have hYG : ∀ m ∈ S, Y ≠ hd.G m := by
              intro m hm hYm
              have hmu : m ≠ u := fun h => hYu (h ▸ hYm)
              have hmo : m ≠ o := fun h => hYo (h ▸ hYm)
              apply hdiff
              rw [hYm]
              exact hd.kill m hm _ _ (hκ m hm hmu hmo).1 (hκ m hm hmu hmo).2
            have hLY : Live S l hd.G R Y := Live.step hLX hY huse hYG
            exact (ih Y hY (by omega) hLY hdiff).tail ⟨hLY, hLX, huse⟩
  by_contra hne
  have hLP := hd.ch_live hLQ hP
  have h1 := inv (P.rk + 1) P (hLP.mem hRl) (by omega) hLP hne
  rcases hd.p5 hCo h1 with h2 | h2
  · have := hCmin P hP h2
    omega
  · have := hd.hr_rk hmin hRl h2
    omega

/-! ### The inputs of the argument -/

/-- Addresses `k`, `e`, `j`; data: `s` at `k`, `t` at `e`, `dj` at `j`, every other reader killed. -/
noncomputable def Hard.zz (hd : Hard sel S l) (k e j : ι) (p q r dj s t : Bool) : Fin N → Bool :=
  sel.pt k e j p q r (fun m => if m = k then s else if m = e then t else if m = j then dj else hd.κ m)

private theorem wm__gh_jkivilin_1e5d279d_6 : True := trivial

theorem Hard.zz_x (hd : Hard sel S l) (k e j : ι) (p q r dj s t : Bool) (m : ι) :
    hd.zz k e j p q r dj s t (sel.x m) =
      if m = k then s else if m = e then t else if m = j then dj else hd.κ m := by
  unfold Hard.zz
  rw [Sel.pt_x]

theorem Hard.zz_diff (hd : Hard sel S l) (k e j : ι) (p q r dj s t dj' s' t' : Bool) (v : Fin N)
    (h : hd.zz k e j p q r dj s t v ≠ hd.zz k e j p q r dj' s' t' v) :
    (v = sel.x k ∧ s ≠ s') ∨ (v = sel.x e ∧ t ≠ t') ∨ (v = sel.x j ∧ dj ≠ dj') := by
  obtain ⟨m, rfl, hm⟩ := sel.pt_diff _ _ _ _ _ _ _ _ _ h
  by_cases hmk : m = k
  · subst hmk
    left
    exact ⟨rfl, by simpa using hm⟩
  · by_cases hme : m = e
    · subst hme
      right; left
      exact ⟨rfl, by simpa [hmk] using hm⟩
    · by_cases hmj : m = j
      · subst hmj
        right; right
        exact ⟨rfl, by simpa [hmk, hme] using hm⟩
      · exact absurd (by simp [hmk, hme, hmj]) hm

theorem Hard.zz_g (hd : Hard sel S l) (hF : sel.F S g) {k e j : ι} (hk : k ∈ S) (he : e ∈ S) (hj : j ∈ S)
    (hke : k ≠ e) (hkj : k ≠ j) (hej : e ≠ j) (p q r dj s t : Bool) :
    g (hd.zz k e j p q r dj s t) = bval p q r s t dj := by
  unfold Hard.zz
  rw [Sel.F_mk hF hk he hj]
  simp [Ne.symm hke, Ne.symm hkj, Ne.symm hej]

end flow



/-! ### Two users of readers on the same chain: impossible below the last reader -/

section claim

variable {N : ℕ} {ι : Type} [DecidableEq ι] {sel : Sel N ι} {S : Finset ι} {l : List (Node N)} {g : Fn N}

theorem Hard.claim_aux (hd : Hard sel S l) (hmin : Min l g) (hF : sel.F S g) (hs : 2 ≤ S.card) {R : Node N}
    (hRl : R ∈ l) (hRt : Twin R.fn g) {k e j : ι} (hk : k ∈ S) (he : e ∈ S) (hj : j ∈ S) (hke : k ≠ e)
    (hkj : k ≠ j) (hej : e ≠ j) (hrk : (hd.G k).rk < (hd.G e).rk)
    (hjmax : ∀ m ∈ S, (hd.G m).rk ≤ (hd.G j).rk) {c : Node N}
    (hck : Relation.ReflTransGen (hd.Stp R) (hd.Q k) c)
    (hce : Relation.ReflTransGen (hd.Stp R) (hd.Q e) c) : False := by
  classical
  have hl := hmin.1
  have hRG : ∀ i ∈ S, R ≠ hd.G i := fun i hi => hd.out_ne hmin hF hs hRl hRt hi
  have hLk := hd.Q_live hmin hF hs hRl hRt hk
  have hLe := hd.Q_live hmin hF hs hRl hRt he
  have hex : ∃ r, ∃ X, Relation.ReflTransGen (hd.Stp R) (hd.Q k) X ∧
      Relation.ReflTransGen (hd.Stp R) (hd.Q e) X ∧ X.rk = r := ⟨c.rk, c, hck, hce, rfl⟩
  obtain ⟨C, hCk, hCe, hCr⟩ := Nat.find_spec hex
  have hCmin : ∀ X, Relation.ReflTransGen (hd.Stp R) (hd.Q k) X →
      Relation.ReflTransGen (hd.Stp R) (hd.Q e) X → C.rk ≤ X.rk := fun X h1 h2 => by
    rw [hCr]; exact Nat.find_min' hex ⟨X, h1, h2, rfl⟩
  have hCl := (hd.ch_live hLk hCk).mem hRl
  -- the two sources of the meeting node
  have hPk : ∃ P ∈ l, Uses C P ∧
      (P = hd.G k ∨ (Relation.ReflTransGen (hd.Stp R) (hd.Q k) P ∧ P.rk < C.rk)) := by
    rcases Relation.ReflTransGen.cases_tail hCk with h | ⟨P, hP, hst⟩
    · exact ⟨hd.G k, hd.hG k hk, by rw [h]; exact (hd.hQ k hk).2, Or.inl rfl⟩
    · exact ⟨P, hst.1.mem hRl, hst.2.2.1, Or.inr ⟨hP, hd.stp_rk hmin hRl hst⟩⟩
  have hPe : ∃ P ∈ l, Uses C P ∧
      (P = hd.G e ∨ (Relation.ReflTransGen (hd.Stp R) (hd.Q e) P ∧ P.rk < C.rk)) := by
    rcases Relation.ReflTransGen.cases_tail hCe with h | ⟨P, hP, hst⟩
    · exact ⟨hd.G e, hd.hG e he, by rw [h]; exact (hd.hQ e he).2, Or.inl rfl⟩
    · exact ⟨P, hst.1.mem hRl, hst.2.2.1, Or.inr ⟨hP, hd.stp_rk hmin hRl hst⟩⟩
  obtain ⟨Pk, hPkl, hPku, hPkc⟩ := hPk
  obtain ⟨Pe, hPel, hPeu, hPec⟩ := hPe
  have hPne : Pk ≠ Pe := by
    rintro rfl
    rcases hPkc with h1 | ⟨h1, h1r⟩ <;> rcases hPec with h2 | ⟨h2, h2r⟩
    · exact hke (hd.G_inj hmin hF hk he (h1.symm.trans h2))
    · exact Live.notG hRG (hd.ch_live hLe h2) k hk h1
    · exact Live.notG hRG (hd.ch_live hLk h1) e he h2
    · have := hCmin Pk h1 h2
      omega
  obtain ⟨o, ho, hoT⟩ : ∃ o : Bool → Bool → Bool, (∀ z, C.fn z = o (Pk.fn z) (Pe.fn z)) ∧
      ((∃ γ, ∀ a b, o a b = xor (xor a b) γ) ∨ ∃ v c0, ∀ b, o v b = c0) := by
    obtain ⟨hd1, hd2⟩ := hmin.nondeg hCl
    rcases hPku with ⟨bk, hbk⟩ | ⟨bk, hbk⟩ <;> rcases hPeu with ⟨be, hbe⟩ | ⟨be, hbe⟩
    · exact absurd (hmin.twin_eq hPkl hPel (Twin.trans ⟨bk, hbk⟩ (Twin.symm ⟨be, hbe⟩))) hPne
    · refine ⟨fun a b => C.op (xor a bk) (xor b be), fun z => ?_, ?_⟩
      · show C.op (C.u z) (C.w z) = _
        rw [hbk, hbe]
      · rcases op_cases C.op with h | h | ⟨γ, hγ⟩ | ⟨⟨t, c0, ht⟩, -⟩
        · exact absurd h hd1
        · exact absurd h hd2
        · left
          refine ⟨xor (xor bk be) γ, fun a b => ?_⟩
          show C.op (xor a bk) (xor b be) = _
          rw [hγ]
          cases a <;> cases b <;> cases bk <;> cases be <;> cases γ <;> rfl
        · right
          refine ⟨xor t bk, c0, fun b => ?_⟩
          show C.op (xor (xor t bk) bk) (xor b be) = c0
          have : xor (xor t bk) bk = t := by cases t <;> cases bk <;> rfl
          rw [this]
          exact ht _
    · refine ⟨fun a b => C.op (xor b be) (xor a bk), fun z => ?_, ?_⟩
      · show C.op (C.u z) (C.w z) = _
        rw [hbk, hbe]
      · rcases op_cases C.op with h | h | ⟨γ, hγ⟩ | ⟨-, ⟨t, c0, ht⟩⟩
        · exact absurd h hd1
        · exact absurd h hd2
        · left
          refine ⟨xor (xor bk be) γ, fun a b => ?_⟩
          show C.op (xor b be) (xor a bk) = _
          rw [hγ]
          cases a <;> cases b <;> cases bk <;> cases be <;> cases γ <;> rfl
        · right
          refine ⟨xor t bk, c0, fun b => ?_⟩
          show C.op (xor b be) (xor (xor t bk) bk) = c0
          have : xor (xor t bk) bk = t := by cases t <;> cases bk <;> rfl
          rw [this]
          exact ht _
    · exact absurd (hmin.twin_eq hPkl hPel (Twin.trans ⟨bk, hbk⟩ (Twin.symm ⟨be, hbe⟩))) hPne
  -- the inputs
  have zv : ∀ p q r s t s' t' v, hd.zz k e j p q r (hd.κ j) s t v ≠ hd.zz k e j p q r (hd.κ j) s' t' v →
      v = sel.x k ∨ v = sel.x e := by
    intro p q r s t s' t' v h
    rcases hd.zz_diff _ _ _ _ _ _ _ _ _ _ _ _ _ h with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact absurd rfl h.2
  have zκ : ∀ p q r s t, ∀ m ∈ S, m ≠ k → m ≠ e →
      hd.zz k e j p q r (hd.κ j) s t (sel.x m) = hd.κ m := by
    intro p q r s t m _ hmk hme
    rw [hd.zz_x, if_neg hmk, if_neg hme]
    split_ifs with h
    · rw [h]
    · rfl
  have zk : ∀ p q r dj s t, hd.zz k e j p q r dj s t (sel.x k) = s := by
    intro p q r dj s t
    rw [hd.zz_x, if_pos rfl]
  have ze : ∀ p q r dj s t, hd.zz k e j p q r dj s t (sel.x e) = t := by
    intro p q r dj s t
    rw [hd.zz_x, if_neg (Ne.symm hke), if_pos rfl]
  have zg := fun p q r dj s t => hd.zz_g hF hk he hj hke hkj hej p q r dj s t
  have F1' : ∀ p q r s t s' t',
      C.fn (hd.zz k e j p q r (hd.κ j) s t) = C.fn (hd.zz k e j p q r (hd.κ j) s' t') →
      bval p q r s t (hd.κ j) = bval p q r s' t' (hd.κ j) := by
    intro p q r s t s' t' hC
    have h1 := hd.F1 hmin hRl hRt hRG hk he hCk hCe hCl (zv p q r s t s' t')
      (fun m hm hmk hme => ⟨zκ p q r s t m hm hmk hme, zκ p q r s' t' m hm hmk hme⟩) hC
    have h2 := twin_agree hRt h1
    rw [zg, zg] at h2
    exact h2
  have F2k' : ∀ p q r s t s' t',
      (hd.G k).fn (hd.zz k e j p q r (hd.κ j) s t) = (hd.G k).fn (hd.zz k e j p q r (hd.κ j) s' t') →
      Pk.fn (hd.zz k e j p q r (hd.κ j) s t) = Pk.fn (hd.zz k e j p q r (hd.κ j) s' t') := by
    intro p q r s t s' t' hG
    rcases hPkc with h | ⟨h, hr⟩
    · rw [h]; exact hG
    · exact hd.F2 hmin hRl hRG hk he hCe hCmin (zv p q r s t s' t')
        (fun m hm hmk hme => ⟨zκ p q r s t m hm hmk hme, zκ p q r s' t' m hm hmk hme⟩) hG hLk h hr
  have F2e' : ∀ p q r s t s' t',
      (hd.G e).fn (hd.zz k e j p q r (hd.κ j) s t) = (hd.G e).fn (hd.zz k e j p q r (hd.κ j) s' t') →
      Pe.fn (hd.zz k e j p q r (hd.κ j) s t) = Pe.fn (hd.zz k e j p q r (hd.κ j) s' t') := by
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_7
    intro p q r s t s' t' hG
    rcases hPec with h | ⟨h, hr⟩
    · rw [h]; exact hG
    · exact hd.F2 hmin hRl hRG he hk hCk (fun X h1 h2 => hCmin X h2 h1)
        (fun v hv => (zv p q r s t s' t' v hv).symm)
        (fun m hm hme hmk => ⟨zκ p q r s t m hm hmk hme, zκ p q r s' t' m hm hmk hme⟩) hG hLe h hr
  -- the other source of the reader of `x k` sees neither `x k` nor `x e`
  have hkind : ∀ p q r s t t',
      hd.h k (hd.zz k e j p q r (hd.κ j) s t) = hd.h k (hd.zz k e j p q r (hd.κ j) s t') := by
    intro p q r s t t'
    apply src_agree hl (hd.hh k hk)
    · intro nd hnd p' hp' hz
      right
      rcases hd.zz_diff _ _ _ _ _ _ _ _ _ _ _ _ _ hz with h | h | h
      · exact absurd rfl h.2
      · rw [h.1] at hp'
        rw [hd.hR e he nd hnd hp']
        exact le_of_lt hrk
      · exact absurd rfl h.2
    · intro p' hp'
      by_contra hz
      rcases hd.zz_diff _ _ _ _ _ _ _ _ _ _ _ _ _ hz with h | h | h
      · exact h.2 rfl
      · have := (hd.hhr k hk p' hp').1
        rw [h.1] at this
        exact hke (hd.G_inj hmin hF hk he (hd.hR e he _ (hd.hG k hk) this))
      · exact h.2 rfl
  have hPkind : ∀ p q r s t t',
      Pk.fn (hd.zz k e j p q r (hd.κ j) s t) = Pk.fn (hd.zz k e j p q r (hd.κ j) s t') := fun p q r s t t' =>
    F2k' p q r s t s t' (hd.hh2 k hk _ _ (hkind p q r s t t') (by rw [zk, zk]))
  have heind : ∀ p q r s t t',
      hd.h e (hd.zz k e j p q r (hd.κ j) s t) = hd.h e (hd.zz k e j p q r (hd.κ j) s t') := by
    intro p q r s t t'
    apply src_agree hl (hd.hh e he)
    · intro nd hnd p' hp' hz
      right
      rcases hd.zz_diff _ _ _ _ _ _ _ _ _ _ _ _ _ hz with h | h | h
      · exact absurd rfl h.2
      · rw [h.1] at hp'
        rw [hd.hR e he nd hnd hp']
      · exact absurd rfl h.2
    · intro p' hp'
      by_contra hz
      rcases hd.zz_diff _ _ _ _ _ _ _ _ _ _ _ _ _ hz with h | h | h
      · exact h.2 rfl
      · exact (hd.hhr e he p' hp').2 h.1
      · exact h.2 rfl
  -- (A) the meeting node is of type XOR
  have hXor : ∃ γ, ∀ a b, o a b = xor (xor a b) γ := by
    rcases hoT with h | ⟨v, c0, hv0⟩
    · exact h
    · exfalso
      by_cases hex1 : ∃ s0, Pk.fn (hd.zz k e j false false false (hd.κ j) s0 false) = v
      · obtain ⟨s0, hs0⟩ := hex1
        have h1 : Pk.fn (hd.zz k e j false false false (hd.κ j) s0 true) = v := by
          rw [← hs0]; exact (hPkind false false false s0 false true).symm
        have := F1' false false false s0 false s0 true (by rw [ho, ho, hs0, h1, hv0, hv0])
        revert this
        generalize hd.κ j = c
        cases s0 <;> cases c <;> decide
      · push_neg at hex1
        have hPc : ∀ s t, Pk.fn (hd.zz k e j false false false (hd.κ j) s t) = !v := by
          intro s t
          have h1 := hex1 s
          rw [hPkind false false false s false t] at h1
          revert h1
          generalize Pk.fn (hd.zz k e j false false false (hd.κ j) s t) = a
          cases a <;> cases v <;> simp
        obtain ⟨ve, hve⟩ := hd.hh3 e he
        have Cdep : ∀ s t s' t', (hd.G e).fn (hd.zz k e j false false false (hd.κ j) s t) =
            (hd.G e).fn (hd.zz k e j false false false (hd.κ j) s' t') →
            bval false false false s t (hd.κ j) = bval false false false s' t' (hd.κ j) := by
          intro s t s' t' hG
          apply F1'
          rw [ho, ho, hPc, hPc, F2e' _ _ _ _ _ _ _ hG]
        by_cases hex2 : ∃ s0, hd.h e (hd.zz k e j false false false (hd.κ j) s0 false) = ve
        · obtain ⟨s0, hs0⟩ := hex2
          have := Cdep s0 false s0 true
            (hve _ _ hs0 ((heind false false false s0 false true).symm.trans hs0))
          revert this
          generalize hd.κ j = c
          cases s0 <;> cases c <;> decide
        · push_neg at hex2
          have hh : hd.h e (hd.zz k e j false false false (hd.κ j) false false) =
              hd.h e (hd.zz k e j false false false (hd.κ j) true false) := by
            have a := hex2 false
            have b := hex2 true
            revert a b
            generalize hd.h e (hd.zz k e j false false false (hd.κ j) false false) = a
            generalize hd.h e (hd.zz k e j false false false (hd.κ j) true false) = b
            cases a <;> cases b <;> cases ve <;> simp
          have := Cdep false false true false (hd.hh2 e he _ _ hh (by rw [ze, ze]))
          revert this
          generalize hd.κ j = c
          cases c <;> decide
  obtain ⟨γ, hγ⟩ := hXor
  -- (B) with q = 1 the other source of the reader of `x e` depends on `x k`
  have hB : hd.h e (hd.zz k e j true true (hd.κ j) (hd.κ j) false false) ≠
      hd.h e (hd.zz k e j true true (hd.κ j) (hd.κ j) true false) := by
    intro hh
    have hGe : ∀ t, (hd.G e).fn (hd.zz k e j true true (hd.κ j) (hd.κ j) false t) =
        (hd.G e).fn (hd.zz k e j true true (hd.κ j) (hd.κ j) true t) := fun t =>
      hd.hh2 e he _ _ ((heind true true (hd.κ j) false t false).trans
        (hh.trans (heind true true (hd.κ j) true false t))) (by rw [ze, ze])
    have hPe' : ∀ t, Pe.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) true t) =
        Pe.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) false t) := fun t =>
      (F2e' _ _ _ _ _ _ _ (hGe t)).symm
    have hC : ∀ s t, C.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) s t) =
        xor (xor (Pk.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) s false))
          (Pe.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) false t))) γ := by
      intro s t
      rw [ho, hγ, hPkind true true (hd.κ j) s t false]
      cases s
      · rfl
      · rw [hPe' t]
    by_cases ha : Pk.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) false false) =
        Pk.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) true false)
    · have := F1' true true (hd.κ j) false true true true (by rw [hC, hC, ha])
      revert this
      generalize hd.κ j = c
      cases c <;> decide
    · by_cases hb : Pe.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) false false) =
          Pe.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) false true)
      · have := F1' true true (hd.κ j) true false true true (by rw [hC, hC, hb])
        revert this
        generalize hd.κ j = c
        cases c <;> decide
      · have := F1' true true (hd.κ j) false false true true (by
          rw [hC, hC]
          revert ha hb
          generalize Pk.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) false false) = a0
          generalize Pk.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) true false) = a1
          generalize Pe.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) false false) = b0
          generalize Pe.fn (hd.zz k e j true true (hd.κ j) (hd.κ j) false true) = b1
          cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases γ <;> simp)
        revert this
        generalize hd.κ j = c
        cases c <;> decide
  -- (C) the third address
  obtain ⟨ve, hve⟩ := hd.hh3 e he
  obtain ⟨s1, hs1⟩ : ∃ s1, hd.h e (hd.zz k e j true true (hd.κ j) (hd.κ j) s1 false) = ve := by
    by_contra hno
    push_neg at hno
    apply hB
    have a := hno false
    have b := hno true
    revert a b
    generalize hd.h e (hd.zz k e j true true (hd.κ j) (hd.κ j) false false) = a
    generalize hd.h e (hd.zz k e j true true (hd.κ j) (hd.κ j) true false) = b
    cases a <;> cases b <;> cases ve <;> simp
  have hw : ∀ t, hd.h e (hd.zz k e j true true (hd.κ j) (!hd.κ j) s1 t) = ve := by
    intro t
    rw [← hs1]
    apply src_agree hl (hd.hh e he)
    · intro nd hnd p' hp' hz
      right
      rcases hd.zz_diff _ _ _ _ _ _ _ _ _ _ _ _ _ hz with h | h | h
      · exact absurd rfl h.2
      · rw [h.1] at hp'
        rw [hd.hR e he nd hnd hp']
      · rw [h.1] at hp'
        rw [hd.hR j hj nd hnd hp']
        exact hjmax e he
    · intro p' hp'
      by_contra hz
      rcases hd.zz_diff _ _ _ _ _ _ _ _ _ _ _ _ _ hz with h | h | h
      · exact h.2 rfl
      · exact (hd.hhr e he p' hp').2 h.1
      · have := (hd.hhr e he p' hp').1
        rw [h.1] at this
        exact hej (hd.G_inj hmin hF he hj (hd.hR j hj _ (hd.hG e he) this))
  have hGw : (hd.G e).fn (hd.zz k e j true true (hd.κ j) (!hd.κ j) s1 false) =
      (hd.G e).fn (hd.zz k e j true true (hd.κ j) (!hd.κ j) s1 true) := hve _ _ (hw false) (hw true)
  have hall := agree_all hl (z := hd.zz k e j true true (hd.κ j) (!hd.κ j) s1 false)
    (z' := hd.zz k e j true true (hd.κ j) (!hd.κ j) s1 true) (by
      intro nd hnd p' hp' hz
      rcases hd.zz_diff _ _ _ _ _ _ _ _ _ _ _ _ _ hz with h | h | h
      · exact absurd rfl h.2
      · rw [h.1] at hp'
        rw [hd.hR e he nd hnd hp']
        exact hGw
      · exact absurd rfl h.2)
  have := twin_agree hRt (hall R hRl)
  rw [zg, zg] at this
  revert this
  generalize hd.κ j = c
  cases s1 <;> cases c <;> decide

/-- **The last case.** -/
theorem Hard.final (hd : Hard sel S l) (hmin : Min l g) (hF : sel.F S g) (hs : 2 ≤ S.card) :
    3 * S.card ≤ l.length + 3 := by
  classical
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨R, hRl, hRt⟩ := out_node hmin.2.1 (Sel.nontriv hF hi0)
  have hcount := hd.count hmin hF hs hRl hRt
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image S (fun m => (hd.G m).rk) ⟨i0, hi0⟩
  have hroot : ∀ k ∈ S.erase j, ∃ c, c ∈ hd.Zs R ∧ Relation.ReflTransGen (hd.Stp R) (hd.Q k) c := by
    intro k hk
    obtain ⟨c, h1, h2⟩ := hd.root hmin hRl (l.map Node.rk).sum (hd.Q k)
      (hd.Q_live hmin hF hs hRl hRt (Finset.mem_of_mem_erase hk)) (Nat.le_add_left _ _)
    exact ⟨c, h1, h2⟩
  haveI : Nonempty (Node N) := ⟨R⟩
  choose! ρ hρ using hroot
  have hinj : Set.InjOn ρ (S.erase j : Finset ι) := by
    intro k hk e he hke
    by_contra hne
    have hk' := Finset.mem_erase.1 (Finset.mem_coe.1 hk)
    have he' := Finset.mem_erase.1 (Finset.mem_coe.1 he)
    have hck := (hρ k (Finset.mem_coe.1 hk)).2
    have hce := (hρ e (Finset.mem_coe.1 he)).2
    rw [hke] at hck
    have hrne : (hd.G k).rk ≠ (hd.G e).rk := fun h =>
      hne (hd.G_inj hmin hF hk'.2 he'.2 (rk_inj hmin.1 (hd.hG k hk'.2) (hd.hG e he'.2) h))
    rcases Nat.lt_or_gt_of_ne hrne with h | h
    · exact hd.claim_aux hmin hF hs hRl hRt hk'.2 he'.2 hj hne hk'.1 he'.1 h hjmax hck hce
    · exact hd.claim_aux hmin hF hs hRl hRt he'.2 hk'.2 hj (Ne.symm hne) he'.1 hk'.1 h hjmax hce hck
  have hcard : (S.erase j).card ≤ (hd.Zs R).card :=
    Finset.card_le_card_of_injOn ρ (fun k hk => (hρ k hk).1) hinj
  rw [Finset.card_erase_of_mem hj] at hcard
  omega

end claim



variable {n : ℕ}

private theorem wm__gh_jkivilin_1e5d279d_7 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_8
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

/-! ### The chain step: a reader `L = x_p + E` with one user `H = L + e2` becomes `x_p + (E + e2)` -/

def chE (E e2 : Fn n) (r : ℕ) : Node n := ⟨fun a b => xor a b, E, e2, 2 * r⟩

private theorem wm__gh_jkivilin_1e5d279d_8 : True := trivial

def chC (j : Fin n) (E e2 : Fn n) (c : Bool) (r : ℕ) : Node n :=
  ⟨fun a b => xor (xor a b) c, fun x => x j, (chE E e2 r).fn, 2 * r + 1⟩

noncomputable abbrev chL (l : List (Node n)) (C H : Node n) (j : Fin n) (E e2 : Fn n) (c : Bool) :
    List (Node n) :=
  surg l C H (chE E e2 H.rk) (chC j E e2 c H.rk)

theorem chain1 {l : List (Node n)} {f : Fn n} (hmin : Min l f) {p : Fin n} {L : Node n} (hL : L ∈ l)
    {E : Fn n} {cL : Bool} (hLsrc : (Lit p L.u ∧ L.w = E) ∨ (Lit p L.w ∧ L.u = E))
    (hLfn : ∀ x, L.fn x = xor (xor (x p) (E x)) cL) (hLout : ¬ Twin L.fn f) {H : Node n} (hH : H ∈ l)
    (hHu : Uses H L) (huniq : ∀ a ∈ l, Uses a L → a = H) (hk : ¬ KillBy H L) :
    ∃ (l' : List (Node n)) (C' : Node n), Min l' f ∧ l'.length = l.length ∧ C' ∈ l' ∧
      C'.rk = 2 * H.rk + 1 ∧ ¬ KillAt C' p ∧ Reads C' p ∧
      (∀ x ∈ l', Reads x p → x = C' ∨ ∃ nd ∈ l, nd ≠ L ∧ nd ≠ H ∧ Reads nd p ∧ x = dbl nd) ∧
      (∀ nd ∈ l, nd ≠ L → nd ≠ H → dbl nd ∈ l') ∧
      ab l' (2 * H.rk + 1) = ab l H.rk ∧
      (∀ r, ab l' (2 * r) + (if r < L.rk then 1 else 0) = (if r ≤ H.rk then 1 else 0) + ab l r) ∧
      L.rk < H.rk ∧ ¬ Reads H p := by
  have hl := hmin.1
  have hrk : L.rk < H.rk := hmin.uses_rk hH hL hHu
  have hLH : L ≠ H := ne_of_rk_lt hrk
  obtain ⟨e2, c2, hHsrc, hHfn⟩ := xor_user hmin hH hHu hk
  have hntL : ¬ Triv L.fn := fun h => hmin.no_erase hL (Or.inl h)
  have hntH : ¬ Triv H.fn := fun h => hmin.no_erase hH (Or.inl h)
  have hE : Avail l L.rk E := by
    rcases hLsrc with ⟨-, h⟩ | ⟨-, h⟩
    · rw [← h]; exact (hl.2 L hL).2
    · rw [← h]; exact (hl.2 L hL).1
  have he2 : Avail l H.rk e2 := by
    rcases hHsrc with ⟨-, h⟩ | ⟨-, h⟩
    · rw [← h]; exact (hl.2 H hH).2
    · rw [← h]; exact (hl.2 H hH).1
  have hnLE : ¬ Twin L.fn E := fun ht => hmin.no_erase hL (hE.twin ht.symm)
  have hnLe2 : ¬ Twin L.fn e2 := by
    rintro ⟨b, hb⟩
    apply hntH
    refine Or.inl ⟨xor b c2, funext fun x => ?_⟩
    rw [hHfn, hb]; beta_reduce
    generalize L.fn x = t
    cases t <;> cases b <;> cases c2 <;> rfl
  have hEp : ¬ Lit p E := by
    rintro ⟨b, hb⟩
    apply hntL
    refine Or.inl ⟨xor b cL, funext fun x => ?_⟩
    rw [hLfn, hb]; beta_reduce
    generalize x p = t
    cases t <;> cases b <;> cases cL <;> rfl
  have he2p : ¬ Lit p e2 := by
    rintro ⟨b, hb⟩
    apply hmin.no_erase hH
    have ht : Twin E H.fn := by
      refine ⟨xor (xor cL b) c2, funext fun x => ?_⟩
      rw [hHfn, hLfn, hb]; beta_reduce
      generalize x p = t; generalize E x = s
      cases t <;> cases s <;> cases b <;> cases cL <;> cases c2 <;> rfl
    exact (hE.mono (fun a h => h) (le_of_lt hrk)).twin ht
  have hfn : (chC p E e2 (xor cL c2) H.rk).fn = H.fn := by
    funext x
    show xor (xor (x p) (xor (E x) (e2 x))) (xor cL c2) = H.fn x
    rw [hHfn, hLfn]
    generalize x p = t; generalize E x = s; generalize e2 x = w
    cases t <;> cases s <;> cases w <;> cases cL <;> cases c2 <;> rfl
  have hmemE : chE E e2 H.rk ∈ chL l L H p E e2 (xor cL c2) := List.mem_cons_self
  have hmemC : chC p E e2 (xor cL c2) H.rk ∈ chL l L H p E e2 (xor cL c2) :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have T : ∀ r g, Avail l r g → ¬ Twin L.fn g → Avail (chL l L H p E e2 (xor cL c2)) (2 * r) g := by
    intro r g hg hng
    apply surg_transfer _ _ _ _ hg
    intro x hx' hx hxr hxt
    rcases hx' with h | h
    · rw [h] at hxt; exact absurd hxt hng
    · rw [h] at hxr hxt
      exact Or.inr ⟨_, hmemC, by show 2 * H.rk + 1 < 2 * r; omega, by rw [hfn]; exact hxt⟩
  have hnet : Net (chL l L H p E e2 (xor cL c2)) := by
    apply surg_net hl L H _ _ (by show 2 * H.rk ≠ 2 * H.rk + 1; omega)
    · intro nd hnd h1 h2
      have : nd.rk ≠ H.rk := fun h => h2 (rk_inj hl hnd hH h)
      constructor
      · show 2 * nd.rk ≠ 2 * H.rk; omega
      · show 2 * nd.rk ≠ 2 * H.rk + 1; omega
    · exact ⟨(T L.rk E hE hnLE).mono (fun a h => h) (by show 2 * L.rk ≤ 2 * H.rk; omega),
        T H.rk e2 he2 hnLe2⟩
    · exact ⟨Or.inl (Or.inr ⟨p, false, by funext x; simp [chC]⟩),
        Or.inr ⟨_, hmemE, by show 2 * H.rk < 2 * H.rk + 1; omega, Twin.refl _⟩⟩
    · intro nd hnd h1 h2
      exact ⟨T _ _ (hl.2 nd hnd).1 (fun ht => h2 (huniq nd hnd (Or.inl ht))),
        T _ _ (hl.2 nd hnd).2 (fun ht => h2 (huniq nd hnd (Or.inr ht)))⟩
  have hcomp : Computes (chL l L H p E e2 (xor cL c2)) f := by
    obtain ⟨r, hr⟩ := hmin.2.1
    exact ⟨2 * r, T r f hr hLout⟩
  have hlen : (chL l L H p E e2 (xor cL c2)).length = l.length := surg_len hL hH hLH _ _
  have hmin' := surg_min hmin hnet hcomp hlen
  refine ⟨chL l L H p E e2 (xor cL c2), chC p E e2 (xor cL c2) H.rk, hmin', hlen, hmemC, rfl, ?_,
    Or.inl ⟨false, by funext x; simp [chC]⟩, ?_, fun nd hnd h1 h2 => mem_surg_old hnd h1 h2, ?_, ?_, hrk, ?_⟩
  · rintro (⟨-, t, c0, h⟩ | ⟨-, t, c0, h⟩)
    · have h0 := h false
      have h1 := h true
      simp only [chC] at h0 h1
      rw [← h1] at h0
      revert h0
      cases t <;> cases (xor cL c2) <;> decide
    · have h0 := h false
      have h1 := h true
      simp only [chC] at h0 h1
      rw [← h1] at h0
      revert h0
      cases t <;> cases (xor cL c2) <;> decide
  · intro x hx hR
    rcases surg_cases hl hx with rfl | rfl | ⟨nd, h3, h4, h5, rfl⟩
    · rcases hR with h | h
      · exact absurd h hEp
      · exact absurd h he2p
    · exact Or.inl rfl
    · exact Or.inr ⟨nd, h3, h4, h5, hR, rfl⟩
  · have h := ab_surg hL hH hLH (chE E e2 H.rk) (chC p E e2 (xor cL c2) H.rk) (2 * H.rk + 1)
    rw [ab_dbl'] at h
    have e1 : (chE E e2 H.rk).rk = 2 * H.rk := rfl
    have e2' : (chC p E e2 (xor cL c2) H.rk).rk = 2 * H.rk + 1 := rfl
    rw [e1, e2'] at h
    show ab (surg l L H (chE E e2 H.rk) (chC p E e2 (xor cL c2) H.rk)) (2 * H.rk + 1) = ab l H.rk
    split_ifs at h <;> omega
  · intro r
    have h := ab_surg hL hH hLH (chE E e2 H.rk) (chC p E e2 (xor cL c2) H.rk) (2 * r)
    rw [ab_dbl] at h
    have e1 : (chE E e2 H.rk).rk = 2 * H.rk := rfl
    have e2' : (chC p E e2 (xor cL c2) H.rk).rk = 2 * H.rk + 1 := rfl
    rw [e1, e2'] at h
    show ab (surg l L H (chE E e2 H.rk) (chC p E e2 (xor cL c2) H.rk)) (2 * r) + _ = _
    split_ifs at h ⊢ <;> omega
  · have hnl : ∀ s : Fn n, Twin L.fn s → ¬ Lit p s := by
      rintro s ht ⟨b, hb⟩
      exact hntL (Triv.twin (Or.inr ⟨p, b, hb⟩) ht.symm)
    rintro (h | h)
    · rcases hHsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnl _ h1 h
      · rw [h2] at h; exact he2p h
    · rcases hHsrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at h; exact he2p h
      · exact hnl _ h1 h



/-! ### Removing three nodes -/

section removal

variable {n : ℕ}

theorem fin3 (σ : (Fin n → Bool) → (Fin n → Bool)) {l : List (Node n)} {f : Fn n} (hmin : Min l f)
    (hnt : ¬ Triv f) (H : PullOK σ l) (ers : List (Node n)) (hnd : ers.Nodup)
    (hers : ∀ a ∈ ers, a ∈ l ∧ Avail (l.map (Node.pullc σ)) a.rk (a.pullc σ).fn) (h3 : ers.length = 3) :
    ∃ l' : List (Node n), Net l' ∧ Computes l' (fun y => f (σ y)) ∧ l'.length + 3 ≤ l.length := by
  obtain ⟨l', h1, h2, h4⟩ := pull_erase σ hmin.1 H hmin.2.1 hnt ers hnd hers
  exact ⟨l', h1, h2, by omega⟩

theorem not_out {σ : (Fin n → Bool) → (Fin n → Bool)} {f : Fn n}
    (hgc : ¬ ∃ d, (fun y => f (σ y)) = fun _ => d) {M : Node n}
    (hM : ∃ d, (fun y => M.fn (σ y)) = fun _ => d) : ¬ Twin M.fn f :=
  fun ht => hgc (twin_const ht hM)

/-- A constant node with a constant user: both go, and a user of the user. -/
theorem three_chain (σ : (Fin n → Bool) → (Fin n → Bool)) {l : List (Node n)} {f : Fn n} (hmin : Min l f)
    (hnt : ¬ Triv f) (H : PullOK σ l) (hgc : ¬ ∃ d, (fun y => f (σ y)) = fun _ => d) {M D : Node n}
    (hM : M ∈ l) (hD : D ∈ l) (hMc : ∃ d, (fun y => M.fn (σ y)) = fun _ => d)
    (hDc : ∃ d, (fun y => D.fn (σ y)) = fun _ => d) (hDu : Uses D M) :
    ∃ l' : List (Node n), Net l' ∧ Computes l' (fun y => f (σ y)) ∧ l'.length + 3 ≤ l.length := by
  rcases hmin.succ hD with ho | ⟨a, ha, har, hau⟩
  · exact absurd ho (not_out hgc hDc)
  have hrk := hmin.uses_rk hD hM hDu
  have h1 : M ≠ D := ne_of_rk_lt hrk
  have h2 : M ≠ a := ne_of_rk_lt (by omega)
  have h3 : D ≠ a := ne_of_rk_lt har
  refine fin3 σ hmin hnt H [M, D, a] (by simp [h1, h2, h3]) ?_ rfl
  intro b hb
  simp at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨hM, er_const hMc⟩
  · exact ⟨hD, er_const hDc⟩
  · exact ⟨ha, er_user hmin.1 H hDc ha hau⟩

/-- A constant node with two users. -/
theorem three_users (σ : (Fin n → Bool) → (Fin n → Bool)) {l : List (Node n)} {f : Fn n} (hmin : Min l f)
    (hnt : ¬ Triv f) (H : PullOK σ l) {M a a' : Node n} (hM : M ∈ l) (ha : a ∈ l) (ha' : a' ∈ l)
    (hne : a ≠ a') (hMc : ∃ d, (fun y => M.fn (σ y)) = fun _ => d) (hu : Uses a M) (hu' : Uses a' M) :
    ∃ l' : List (Node n), Net l' ∧ Computes l' (fun y => f (σ y)) ∧ l'.length + 3 ≤ l.length := by
  have h1 : M ≠ a := ne_of_rk_lt (hmin.uses_rk ha hM hu)
  have h2 : M ≠ a' := ne_of_rk_lt (hmin.uses_rk ha' hM hu')
  refine fin3 σ hmin hnt H [M, a, a'] (by simp [h1, h2, hne]) ?_ rfl
  intro b hb
  simp at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨hM, er_const hMc⟩
  · exact ⟨ha, er_user hmin.1 H hMc ha hu⟩
  · exact ⟨ha', er_user hmin.1 H hMc ha' hu'⟩

/-- A constant node and another erasable node. -/
theorem three_reader (σ : (Fin n → Bool) → (Fin n → Bool)) {l : List (Node n)} {f : Fn n} (hmin : Min l f)
    (hnt : ¬ Triv f) (H : PullOK σ l) (hgc : ¬ ∃ d, (fun y => f (σ y)) = fun _ => d) {M N' : Node n}
    (hM : M ∈ l) (hN' : N' ∈ l) (hne : N' ≠ M) (hMc : ∃ d, (fun y => M.fn (σ y)) = fun _ => d)
    (hN'e : Avail (l.map (Node.pullc σ)) N'.rk (N'.pullc σ).fn)
    (hN'c : Uses N' M → ∃ d, (fun y => N'.fn (σ y)) = fun _ => d) :
    ∃ l' : List (Node n), Net l' ∧ Computes l' (fun y => f (σ y)) ∧ l'.length + 3 ≤ l.length := by
  rcases hmin.succ hM with ho | ⟨a, ha, har, hau⟩
  · exact absurd ho (not_out hgc hMc)
  by_cases haN : a = N'
  · subst haN
    exact three_chain σ hmin hnt H hgc hM ha hMc (hN'c hau) hau
  · have h1 : M ≠ N' := Ne.symm hne
    have h2 : M ≠ a := ne_of_rk_lt har
    have h3 : N' ≠ a := Ne.symm haN
    refine fin3 σ hmin hnt H [M, N', a] (by simp [h1, h2, h3]) ?_ rfl
    intro b hb
    simp at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨hM, er_const hMc⟩
    · exact ⟨hN', hN'e⟩
    · exact ⟨ha, er_user hmin.1 H hMc ha hau⟩

theorem pullOK_const (p : Fin n) (c : Bool) (l : List (Node n)) :
    PullOK (fun z : Fin n → Bool => Function.update z p c) l := by
  intro nd _ _ q _
  left
  by_cases h : q = p
  · subst h
    exact Or.inl ⟨c, by funext y; simp⟩
  · exact Or.inr ⟨q, false, by funext y; simp [Function.update_of_ne h]⟩

theorem reader_erasable {l : List (Node n)} (hl : Net l) (p : Fin n) (c : Bool) {a : Node n} (ha : a ∈ l)
    (hR : Reads a p) :
    Avail (l.map (Node.pullc (fun z : Fin n → Bool => Function.update z p c))) a.rk
      (a.pullc (fun z : Fin n → Bool => Function.update z p c)).fn := by
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_9
  apply pullc_erasable _ hl (pullOK_const p c l) ha
  have hc : ∀ y : Fin n → Bool, (fun z : Fin n → Bool => Function.update z p c) y p = c := by
    intro y; simp
  rcases hR with h | h
  · exact Or.inl (lit_const hc h)
  · exact Or.inr (lit_const hc h)

private theorem wm__gh_jkivilin_1e5d279d_9 : True := trivial

theorem kill_const' {N : Node n} {p : Fin n} (h : KillAt N p) :
    ∃ c : Bool, ∃ d, ∀ z : Fin n → Bool, z p = c → N.fn z = d := by
  rcases h with ⟨⟨b, hb⟩, t, c0, hk⟩ | ⟨⟨b, hb⟩, t, c0, hk⟩
  · refine ⟨xor t b, c0, fun z hz => ?_⟩
    have h1 : N.u z = t := by rw [hb]; simp [hz]
    show N.op (N.u z) (N.w z) = c0
    rw [h1]; exact hk _
  · refine ⟨xor t b, c0, fun z hz => ?_⟩
    have h1 : N.w z = t := by rw [hb]; simp [hz]
    show N.op (N.u z) (N.w z) = c0
    rw [h1]; exact hk _

/-! ### Every reader of type XOR -/

theorem xor_case {g : Fn n} (p : Fin n) (hnt : ¬ Triv g)
    (hgc : ∀ φ : Fn n, ¬ ∃ d, (fun z => g (Function.update z p (φ z))) = fun _ => d) :
    ∀ m : ℕ, ∀ (l : List (Node n)), Min l g → ∀ L ∈ l, ∀ B ∈ l, Reads L p → Reads B p → ¬ KillAt L p →
      ¬ KillAt B p → (∀ nd ∈ l, Reads nd p → nd = L ∨ nd = B) → ab l L.rk + ab l B.rk ≤ m →
      ∃ φ : Fn n, ∃ l' : List (Node n), Net l' ∧
        Computes l' (fun z => g (Function.update z p (φ z))) ∧ l'.length + 3 ≤ l.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have key : ∀ (l : List (Node n)), Min l g → ∀ L ∈ l, ∀ B ∈ l, Reads L p → Reads B p → ¬ KillAt L p →
        ¬ KillAt B p → (∀ nd ∈ l, Reads nd p → nd = L ∨ nd = B) → ab l L.rk + ab l B.rk ≤ m →
        L.rk ≤ B.rk → ∃ φ : Fn n, ∃ l' : List (Node n), Net l' ∧
          Computes l' (fun z => g (Function.update z p (φ z))) ∧ l'.length + 3 ≤ l.length := by
      intro l hmin L hL B hB hRL hRB hkL hkB hRd hm hLB
      have hl := hmin.1
      obtain ⟨E, cL, hLsrc, hLfn⟩ := xor_reader hmin hL hRL hkL
      have hntL : ¬ Triv L.fn := fun h => hmin.no_erase hL (Or.inl h)
      have hE : Avail l L.rk E := by
        rcases hLsrc with ⟨-, h⟩ | ⟨-, h⟩
        · rw [← h]; exact (hl.2 L hL).2
        · rw [← h]; exact (hl.2 L hL).1
      have hEp : ¬ Lit p E := by
        rintro ⟨b, hb⟩
        apply hntL
        refine Or.inl ⟨xor b cL, funext fun x => ?_⟩
        rw [hLfn, hb]; beta_reduce
        generalize x p = t
        cases t <;> cases b <;> cases cL <;> rfl
      have hEind : ∀ (z : Fin n → Bool) (b : Bool), E z = E (Function.update z p b) := by
        intro z b
        apply src_agree hl hE
        · intro nd hnd p' hp' hz
          right
          have hpp : p' = p := by
            by_contra hne
            exact hz (by rw [Function.update_of_ne hne])
          subst hpp
          rcases hRd nd hnd hp' with h | h
          · rw [h]
          · rw [h]; exact hLB
        · intro p' hp'
          have hne : p' ≠ p := fun h => hEp (h ▸ hp')
          rw [Function.update_of_ne hne]
      have hLc : ∀ e : Bool, (fun y => L.fn ((fun z : Fin n → Bool => Function.update z p (xor (E z) e)) y)) =
          fun _ => xor e cL := by
        intro e
        funext y
        show L.fn (Function.update y p (xor (E y) e)) = xor e cL
        rw [hLfn, ← hEind, Function.update_self]
        generalize E y = t
        cases t <;> cases e <;> cases cL <;> rfl
      have hOK : ∀ e : Bool, PullOK (fun z : Fin n → Bool => Function.update z p (xor (E z) e)) l := by
        intro e nd hnd hnc q hq
        by_cases hqp : q = p
        · subst hqp
          have hE' : (fun y => E ((fun z : Fin n → Bool => Function.update z q (xor (E z) e)) y)) = E := by
            funext y
            exact (hEind y _).symm
          have hsig : (fun y : Fin n → Bool =>
              (fun z : Fin n → Bool => Function.update z q (xor (E z) e)) y q) = fun y => xor (E y) e := by
            funext y
            simp
          rw [hsig]
          rcases hRd nd hnd hq with h | h
          · exact absurd ⟨_, h ▸ hLc e⟩ hnc
          · rcases hE with ht | ⟨b, hb, hbr, ht⟩
            · exact Or.inl (ht.twin ⟨e, rfl⟩)
            · have := pullc_node (fun z : Fin n → Bool => Function.update z q (xor (E z) e)) hb
                (show b.rk < nd.rk by rw [h]; omega) ht
              rw [hE'] at this
              exact this.twin ⟨e, rfl⟩
        · exact Or.inl (Or.inr ⟨q, false, by funext y; simp [Function.update_of_ne hqp]⟩)
      have hLout : ¬ Twin L.fn g := not_out (hgc (fun z => xor (E z) false)) ⟨_, hLc false⟩
      rcases hmin.succ hL with ho | ⟨H, hH, hHr, hHu⟩
      · exact absurd ho hLout
      by_cases hun : ∀ a ∈ l, Uses a L → a = H
      · by_cases hk : KillBy H L
        · rcases hk with ⟨⟨b, hb⟩, t, c0, ht⟩ | ⟨⟨b, hb⟩, t, c0, ht⟩
          · refine ⟨fun z => xor (E z) (xor (xor t b) cL), ?_⟩
            refine three_chain _ hmin hnt (hOK _) (hgc _) hL hH ⟨_, hLc _⟩ ⟨c0, funext fun y => ?_⟩ hHu
            have h1 : H.u (Function.update y p (xor (E y) (xor (xor t b) cL))) = t := by
              rw [hb]
              have := congrFun (hLc (xor (xor t b) cL)) y
              beta_reduce at this ⊢
              rw [this]
              cases t <;> cases b <;> cases cL <;> rfl
            show H.op (H.u _) (H.w _) = c0
            rw [h1]; exact ht _
          · refine ⟨fun z => xor (E z) (xor (xor t b) cL), ?_⟩
            refine three_chain _ hmin hnt (hOK _) (hgc _) hL hH ⟨_, hLc _⟩ ⟨c0, funext fun y => ?_⟩ hHu
            have h1 : H.w (Function.update y p (xor (E y) (xor (xor t b) cL))) = t := by
              rw [hb]
              have := congrFun (hLc (xor (xor t b) cL)) y
              beta_reduce at this ⊢
              rw [this]
              cases t <;> cases b <;> cases cL <;> rfl
            show H.op (H.u _) (H.w _) = c0
            rw [h1]; exact ht _
        · obtain ⟨l', C', hmin', hlen, hC'm, hC'rk, hC'k, hC'R, hRd', hold, hab1, hab2, hrkLH, hHp⟩ :=
            chain1 hmin hL hLsrc hLfn hLout hH hHu hun hk
          have habL := ab_lt hH hrkLH
          by_cases hBL : B = L
          · have hrd : ∀ nd ∈ l', Reads nd p → nd = C' ∨ nd = C' := by
              intro x hx hR
              rcases hRd' x hx hR with h | ⟨nd, hnd, h1, -, h3, -⟩
              · exact Or.inl h
              · rcases hRd nd hnd h3 with h | h
                · exact absurd h h1
                · exact absurd (h.trans hBL) h1
            have hm' : ab l' C'.rk + ab l' C'.rk < m := by
              rw [hC'rk, hab1]
              rw [hBL] at hm
              omega
            obtain ⟨φ, l'', h1, h2, h3⟩ := ih _ hm' l' hmin' C' hC'm C' hC'm hC'R hC'R hC'k hC'k hrd le_rfl
            exact ⟨φ, l'', h1, h2, by omega⟩
          · have hBH : B ≠ H := fun h => hHp (h ▸ hRB)
            have hBm : dbl B ∈ l' := hold B hB hBL hBH
            have hrd : ∀ nd ∈ l', Reads nd p → nd = C' ∨ nd = dbl B := by
              intro x hx hR
              rcases hRd' x hx hR with h | ⟨nd, hnd, h1, -, h3, h4⟩
              · exact Or.inl h
              · rcases hRd nd hnd h3 with h | h
                · exact absurd h h1
                · exact Or.inr (by rw [h4, h])
            have hLBlt : L.rk < B.rk := by
              rcases Nat.lt_or_ge L.rk B.rk with h | h
              · exact h
              · exact absurd (rk_inj hl hB hL (by omega)) hBL
            have hBrkne : B.rk ≠ H.rk := fun h => hBH (rk_inj hl hB hH h)
            have hm' : ab l' C'.rk + ab l' (dbl B).rk < m := by
              rw [hC'rk, hab1]
              have h2 := hab2 B.rk
              rw [if_neg (by omega)] at h2
              show ab l H.rk + ab l' (2 * B.rk) < m
              by_cases hBle : B.rk ≤ H.rk
              · rw [if_pos hBle] at h2
                have := ab_lt2 hB hH hBH hLBlt (by omega)
                omega
              · rw [if_neg hBle] at h2
                omega
            obtain ⟨φ, l'', h1, h2, h3⟩ := ih _ hm' l' hmin' C' hC'm (dbl B) hBm hC'R hRB hC'k hkB hrd le_rfl
            exact ⟨φ, l'', h1, h2, by omega⟩
      · push_neg at hun
        obtain ⟨a, ha, hau, haH⟩ := hun
        refine ⟨fun z => xor (E z) false, ?_⟩
        exact three_users _ hmin hnt (hOK false) hL ha hH haH ⟨_, hLc false⟩ hau hHu
    intro l hmin L hL B hB hRL hRB hkL hkB hRd hm
    rcases Nat.le_total L.rk B.rk with h | h
    · exact key l hmin L hL B hB hRL hRB hkL hkB hRd hm h
    · exact key l hmin B hB L hL hRB hRL hkB hkL (fun nd hnd hR => (hRd nd hnd hR).symm) (by omega) h

end removal



/-! ### One data bit: three nodes go, or the bit is in the last case -/

section main

variable {N : ℕ} {ι : Type} [DecidableEq ι] {sel : Sel N ι}

structure HardAt (sel : Sel N ι) (l : List (Node N)) (i : ι) (G Q : Node N) (κ : Bool) (h : Fn N) : Prop where
  hG : G ∈ l
  hR : ∀ nd ∈ l, Reads nd (sel.x i) → nd = G
  kill : ∀ z z' : Fin N → Bool, z (sel.x i) = κ → z' (sel.x i) = κ → G.fn z = G.fn z'
  hh : Avail l G.rk h
  hh2 : ∀ z z' : Fin N → Bool, h z = h z' → z (sel.x i) = z' (sel.x i) → G.fn z = G.fn z'
  hh3 : ∃ v, ∀ z z' : Fin N → Bool, h z = v → h z' = v → G.fn z = G.fn z'
  hhr : ∀ p, Lit p h → Reads G p ∧ p ≠ sel.x i
  hQ : Q ∈ l ∧ Uses Q G
  hQu : ∀ a ∈ l, Uses a G → a = Q

/-- The other source of a reader that its variable can kill. -/
theorem hard_fields {n : ℕ} {l : List (Node n)} {f : Fn n} (hmin : Min l f) {G : Node n} (hG : G ∈ l)
    {p : Fin n} (hk : KillAt G p) :
    ∃ h : Fn n, Avail l G.rk h ∧
      (∀ z z' : Fin n → Bool, h z = h z' → z p = z' p → G.fn z = G.fn z') ∧
      (∃ v, ∀ z z' : Fin n → Bool, h z = v → h z' = v → G.fn z = G.fn z') ∧
      (∀ p', Lit p' h → Reads G p' ∧ p' ≠ p) := by
  obtain ⟨hd1, hd2⟩ := hmin.nondeg hG
  have hntG : ¬ Triv G.fn := fun h => hmin.no_erase hG (Or.inl h)
  have hboth : (∃ t c, ∀ s, G.op t s = c) ∧ (∃ t c, ∀ s, G.op s t = c) := by
    rcases op_cases G.op with h | h | ⟨γ, hγ⟩ | h
    · exact absurd h hd1
    · exact absurd h hd2
    · exfalso
      rcases hk with ⟨-, t, c0, ht⟩ | ⟨-, t, c0, ht⟩
      · have h0 := ht false
        have h1 := ht true
        rw [hγ] at h0 h1
        rw [← h1] at h0
        revert h0
        cases t <;> cases γ <;> decide
      · have h0 := ht false
        have h1 := ht true
        rw [hγ] at h0 h1
        rw [← h1] at h0
        revert h0
        cases t <;> cases γ <;> decide
    · exact h
  rcases hk with ⟨⟨b, hb⟩, -⟩ | ⟨⟨b, hb⟩, -⟩
  · obtain ⟨-, t', c', ht'⟩ := hboth
    refine ⟨G.w, (hmin.1.2 G hG).2, ?_, ⟨t', ?_⟩, ?_⟩
    · intro z z' h1 h2
      show G.op (G.u z) (G.w z) = G.op (G.u z') (G.w z')
      rw [h1, hb]
      beta_reduce
      rw [h2]
    · intro z z' h1 h2
      show G.op (G.u z) (G.w z) = G.op (G.u z') (G.w z')
      rw [h1, h2, ht', ht']
    · intro p' hp'
      refine ⟨Or.inr hp', ?_⟩
      rintro rfl
      obtain ⟨b', hb'⟩ := hp'
      apply hntG
      have e : G.fn = fun x => (fun t => G.op (xor t b) (xor t b')) (x p') := by
        funext x
        show G.op (G.u x) (G.w x) = _
        rw [hb, hb']
      rw [e]
      exact Triv.post (w := fun x => x p') (Or.inr ⟨p', false, by funext x; simp⟩)
        (fun t => G.op (xor t b) (xor t b'))
  · obtain ⟨⟨t', c', ht'⟩, -⟩ := hboth
    refine ⟨G.u, (hmin.1.2 G hG).1, ?_, ⟨t', ?_⟩, ?_⟩
    · intro z z' h1 h2
      show G.op (G.u z) (G.w z) = G.op (G.u z') (G.w z')
      rw [h1, hb]
      beta_reduce
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_10
      rw [h2]
    · intro z z' h1 h2
      show G.op (G.u z) (G.w z) = G.op (G.u z') (G.w z')
      rw [h1, h2, ht', ht']
    · intro p' hp'
      refine ⟨Or.inl hp', ?_⟩
      rintro rfl
      obtain ⟨b', hb'⟩ := hp'
      apply hntG
      have e : G.fn = fun x => (fun t => G.op (xor t b') (xor t b)) (x p') := by
        funext x
        show G.op (G.u x) (G.w x) = _
        rw [hb, hb']
      rw [e]
      exact Triv.post (w := fun x => x p') (Or.inr ⟨p', false, by funext x; simp⟩)
        (fun t => G.op (xor t b') (xor t b))

/-- Two readers, one of which the variable can kill. -/
theorem kill_two {n : ℕ} {l : List (Node n)} {g : Fn n} (hmin : Min l g) (hnt : ¬ Triv g) {p : Fin n}
    (hgc : ∀ φ : Fn n, ¬ ∃ d, (fun z => g (Function.update z p (φ z))) = fun _ => d) {G N' : Node n}
    (hG : G ∈ l) (hN' : N' ∈ l) (hne : N' ≠ G) (hk : KillAt G p) (hR : Reads N' p) :
    ∃ φ : Fn n, ∃ l' : List (Node n), Net l' ∧
      Computes l' (fun z => g (Function.update z p (φ z))) ∧ l'.length + 3 ≤ l.length := by
  obtain ⟨κ, d, hκ⟩ := kill_const' hk
  have hGc : ∃ d, (fun y => G.fn ((fun z : Fin n → Bool => Function.update z p κ) y)) = fun _ => d :=
    ⟨d, funext fun y => hκ _ (by simp)⟩
  have hntG : ¬ Triv G.fn := fun h => hmin.no_erase hG (Or.inl h)
  have bad : ∀ s : Fn n, Lit p s → Twin G.fn s → False := by
    rintro s ⟨b, rfl⟩ ht
    exact hntG (Triv.twin (Or.inr ⟨p, b, rfl⟩) ht.symm)
  have hc : ∀ y : Fin n → Bool, (fun z : Fin n → Bool => Function.update z p κ) y p = κ := by
    intro y; simp
  refine ⟨fun _ => κ, three_reader _ hmin hnt (pullOK_const p κ l) (hgc (fun _ => κ)) hG hN' hne hGc
    (reader_erasable hmin.1 p κ hN' hR) ?_⟩
  intro hu
  rcases hR with h | h <;> rcases hu with h' | h'
  · exact absurd h' (fun h' => bad _ h h')
  · exact fn_const (lit_const hc h) (twin_const h' hGc)
  · exact fn_const (twin_const h' hGc) (lit_const hc h)
  · exact absurd h' (fun h' => bad _ h h')

private theorem wm__gh_jkivilin_1e5d279d_10 : True := trivial

theorem step_or_hard {S : Finset ι} {l : List (Node N)} {g : Fn N} (hmin : Min l g) (hF : sel.F S g)
    (hs : 2 ≤ S.card) {i : ι} (hi : i ∈ S) :
    (∃ φ : Fn N, ∃ l' : List (Node N), Net l' ∧
      Computes l' (fun z => g (Function.update z (sel.x i) (φ z))) ∧ l'.length + 3 ≤ l.length) ∨
    ∃ G Q κ h, HardAt sel l i G Q κ h := by
  have hl := hmin.1
  have hnt := Sel.nontriv hF hi
  obtain ⟨m, hm⟩ : (S.erase i).Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem hi]
    omega
  have hgc : ∀ φ : Fn N, ¬ ∃ d, (fun z => g (Function.update z (sel.x i) (φ z))) = fun _ => d :=
    fun φ => Sel.nonconst (Sel.F_restrict hF i φ) hm
  -- there is a reader
  have hex : ∃ G ∈ l, Reads G (sel.x i) := by
    by_contra hno
    push_neg at hno
    obtain ⟨R, hRl, hRt⟩ := out_node hmin.2.1 hnt
    have h0 := Sel.F_mk hF hi hi hi false true false (fun _ => false)
    have h1 := Sel.F_mk hF hi hi hi false true false (fun m => decide (m = i))
    have hag := agree_all hl (z := sel.pt i i i false true false (fun _ => false))
      (z' := sel.pt i i i false true false (fun m => decide (m = i))) (by
        intro nd hnd p hp hz
        obtain ⟨m', rfl, hm'⟩ := sel.pt_diff _ _ _ _ _ _ _ _ _ hz
        have : m' = i := by
          by_contra hne
          exact hm' (by simp [hne])
        subst this
        exact absurd hp (hno nd hnd))
    have := twin_agree hRt (hag R hRl)
    rw [h0, h1] at this
    simp [bval] at this
  obtain ⟨G, hG, hRG⟩ := hex
  by_cases h2 : ∃ N' ∈ l, N' ≠ G ∧ Reads N' (sel.x i)
  · left
    obtain ⟨N', hN', hNG, hRN'⟩ := h2
    by_cases h3 : ∃ N'' ∈ l, N'' ≠ G ∧ N'' ≠ N' ∧ Reads N'' (sel.x i)
    · obtain ⟨N'', hN'', h31, h32, hRN''⟩ := h3
      refine ⟨fun _ => false, ?_⟩
      refine fin3 (fun z : Fin N → Bool => Function.update z (sel.x i) false) hmin hnt
        (pullOK_const _ false l) [G, N', N''] (by simp [Ne.symm hNG, Ne.symm h31, Ne.symm h32]) ?_ rfl
      intro a ha
      simp at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨hG, reader_erasable hl _ false hG hRG⟩
      · exact ⟨hN', reader_erasable hl _ false hN' hRN'⟩
      · exact ⟨hN'', reader_erasable hl _ false hN'' hRN''⟩
    · have hRd : ∀ nd ∈ l, Reads nd (sel.x i) → nd = G ∨ nd = N' := by
        intro nd hnd hR
        by_contra h
        push_neg at h
        exact h3 ⟨nd, hnd, h.1, h.2, hR⟩
      by_cases hkG : KillAt G (sel.x i)
      · exact kill_two hmin hnt hgc hG hN' hNG hkG hRN'
      · by_cases hkN : KillAt N' (sel.x i)
        · exact kill_two hmin hnt hgc hN' hG (Ne.symm hNG) hkN hRG
        · exact xor_case (sel.x i) hnt hgc _ l hmin G hG N' hN' hRG hRN' hkG hkN hRd le_rfl
  · have hRd1 : ∀ nd ∈ l, Reads nd (sel.x i) → nd = G := by
      intro nd hnd hR
      by_contra h
      exact h2 ⟨nd, hnd, h, hR⟩
    by_cases hkG : KillAt G (sel.x i)
    · obtain ⟨κ, d, hκ⟩ := kill_const' hkG
      have hGc : ∃ d, (fun y => G.fn ((fun z : Fin N → Bool => Function.update z (sel.x i) κ) y)) =
          fun _ => d := ⟨d, funext fun y => hκ _ (by simp)⟩
      rcases hmin.succ hG with ho | ⟨Q, hQ, hQr, hQu⟩
      · exact absurd ho (not_out (hgc (fun _ => κ)) hGc)
      by_cases hun : ∀ a ∈ l, Uses a G → a = Q
      · right
        obtain ⟨h, h1, h2', h3, h4⟩ := hard_fields hmin hG hkG
        exact ⟨G, Q, κ, h, ⟨hG, hRd1, fun z z' hz hz' => (hκ z hz).trans (hκ z' hz').symm, h1, h2', h3, h4,
          ⟨hQ, hQu⟩, hun⟩⟩
      · left
        push_neg at hun
        obtain ⟨a, ha, hau, haQ⟩ := hun
        exact ⟨fun _ => κ, three_users _ hmin hnt (pullOK_const _ κ l) hG ha hQ haQ hGc hau hQu⟩
    · left
      exact xor_case (sel.x i) hnt hgc _ l hmin G hG G hG hRG hRG hkG hkG
        (fun nd hnd hR => Or.inl (hRd1 nd hnd hR)) le_rfl

/-- **Blum's floor for nets.** A net for a function that agrees with the selector on the addresses in `S`
has at least `3 |S| - 3` nodes. -/
theorem blum_net (sel : Sel N ι) : ∀ s : ℕ, ∀ S : Finset ι, S.card = s → ∀ g : Fn N, sel.F S g →
    ∀ l : List (Node N), Net l → Computes l g → 3 * S.card ≤ l.length + 3 := by
  intro s
  induction s with
  | zero => intro S hS g _ l _ _; omega
  | succ s ih =>
    intro S hS g hF l hl hc
    by_cases hs2 : S.card < 2
    · omega
    obtain ⟨l0, hmin, hlen⟩ := exists_min_net hl hc
    by_cases hstep : ∃ i ∈ S, ∃ φ : Fn N, ∃ l' : List (Node N), Net l' ∧
        Computes l' (fun z => g (Function.update z (sel.x i) (φ z))) ∧ l'.length + 3 ≤ l0.length
    · obtain ⟨i, hi, φ, l', h1, h2, h3⟩ := hstep
      have := ih (S.erase i) (by rw [Finset.card_erase_of_mem hi]; omega) _ (Sel.F_restrict hF i φ) l' h1 h2
      rw [Finset.card_erase_of_mem hi] at this
      omega
    · have hall : ∀ i ∈ S, ∃ G Q κ h, HardAt sel l0 i G Q κ h := fun i hi =>
        (step_or_hard hmin hF (by omega) hi).resolve_left (fun h => hstep ⟨i, hi, h⟩)
      haveI : Nonempty (Node N) := ⟨⟨fun _ _ => false, fun _ => false, fun _ => false, 0⟩⟩
      choose! G Q κ h hH using hall
      have hd : Hard sel S l0 :=
        { G := G, Q := Q, κ := κ, h := h
          hG := fun i hi => (hH i hi).hG
          hR := fun i hi => (hH i hi).hR
          kill := fun i hi => (hH i hi).kill
          hh := fun i hi => (hH i hi).hh
          hh2 := fun i hi => (hH i hi).hh2
          hh3 := fun i hi => (hH i hi).hh3
          hhr := fun i hi => (hH i hi).hhr
          hQ := fun i hi => (hH i hi).hQ
          hQu := fun i hi => (hH i hi).hQu }
      have := hd.final hmin hF (by omega)
      omega

end main



/-! ### The function with binary addresses, on the project's circuits -/

section concrete

/-- The bit at a position, `false` beyond the end. -/
def zb {N : ℕ} (z : Fin N → Bool) (m : ℕ) : Bool := if h : m < N then z ⟨m, h⟩ else false

/-- The address in the `k` bits from position `off` on, low bit first. -/
def adr (k : ℕ) {N : ℕ} (z : Fin N → Bool) (off : ℕ) : ℕ :=
  ∑ t ∈ Finset.range k, if zb z (off + t) = true then 2 ^ t else 0

/-- **Blum's function.** Inputs: `2 ^ k` data bits, then the addresses `a`, `b`, `c` of `k` bits each,
then `p`, `q`, `r`. The value is `q (x_a x_b ∨ p x_b (x_c + r)) ∨ ¬q (x_a + x_b)`. -/
def blum (k : ℕ) : Fn (2 ^ k + 3 * k + 3) := fun z =>
  bval (zb z (2 ^ k + 3 * k)) (zb z (2 ^ k + 3 * k + 1)) (zb z (2 ^ k + 3 * k + 2))
    (zb z (adr k z (2 ^ k))) (zb z (adr k z (2 ^ k + k))) (zb z (adr k z (2 ^ k + 2 * k)))

/-- The values of the address bits and of `p`, `q`, `r`. -/
def bctl (k a b c : ℕ) (p q r : Bool) (m : ℕ) : Bool :=
  if m = 2 ^ k + 3 * k then p else if m = 2 ^ k + 3 * k + 1 then q else if m = 2 ^ k + 3 * k + 2 then r
  else if m < 2 ^ k + k then a.testBit (m - 2 ^ k)
  else if m < 2 ^ k + 2 * k then b.testBit (m - (2 ^ k + k))
  else c.testBit (m - (2 ^ k + 2 * k))

def bsel (k : ℕ) : Sel (2 ^ k + 3 * k + 3) (Fin (2 ^ k)) where
  x := fun i => ⟨i.val, by have := i.isLt; omega⟩
  ctl := fun a b c p q r v => bctl k a.val b.val c.val p q r v.val
  hx := fun i j h => Fin.ext (by simpa using congrArg Fin.val h)

theorem sum_bits : ∀ (k a : ℕ), a < 2 ^ k →
    (∑ t ∈ Finset.range k, if a.testBit t = true then 2 ^ t else 0) = a := by
  intro k
  induction k with
  | zero =>
    intro a ha
    simp at ha
    simp [ha]
  | succ k ih =>
    intro a ha
    rw [Finset.sum_range_succ']
    have h1 : ∀ t, (if a.testBit (t + 1) = true then 2 ^ (t + 1) else 0) =
        2 * (if (a / 2).testBit t = true then 2 ^ t else 0) := by
      intro t
      rw [Nat.testBit_succ, pow_succ]
      split_ifs <;> omega
    simp_rw [h1]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    rw [← Finset.mul_sum, ih (a / 2) (by omega)]
    have h0 : (if a.testBit 0 = true then 2 ^ 0 else 0) = a % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
    rw [h0]
    omega

theorem bctl_a (k a b c : ℕ) (p q r : Bool) (t : ℕ) (ht : t < k) :
    bctl k a b c p q r (2 ^ k + t) = a.testBit t := by
  unfold bctl
  rw [if_neg (show ¬ 2 ^ k + t = 2 ^ k + 3 * k by omega),
    if_neg (show ¬ 2 ^ k + t = 2 ^ k + 3 * k + 1 by omega),
    if_neg (show ¬ 2 ^ k + t = 2 ^ k + 3 * k + 2 by omega),
    if_pos (show 2 ^ k + t < 2 ^ k + k by omega), Nat.add_sub_cancel_left]

theorem bctl_b (k a b c : ℕ) (p q r : Bool) (t : ℕ) (ht : t < k) :
    bctl k a b c p q r (2 ^ k + k + t) = b.testBit t := by
  unfold bctl
  rw [if_neg (show ¬ 2 ^ k + k + t = 2 ^ k + 3 * k by omega),
    if_neg (show ¬ 2 ^ k + k + t = 2 ^ k + 3 * k + 1 by omega),
    if_neg (show ¬ 2 ^ k + k + t = 2 ^ k + 3 * k + 2 by omega),
    if_neg (show ¬ 2 ^ k + k + t < 2 ^ k + k by omega),
    if_pos (show 2 ^ k + k + t < 2 ^ k + 2 * k by omega), Nat.add_sub_cancel_left]

theorem bctl_c (k a b c : ℕ) (p q r : Bool) (t : ℕ) (ht : t < k) :
    bctl k a b c p q r (2 ^ k + 2 * k + t) = c.testBit t := by
  unfold bctl
  rw [if_neg (show ¬ 2 ^ k + 2 * k + t = 2 ^ k + 3 * k by omega),
    if_neg (show ¬ 2 ^ k + 2 * k + t = 2 ^ k + 3 * k + 1 by omega),
    if_neg (show ¬ 2 ^ k + 2 * k + t = 2 ^ k + 3 * k + 2 by omega),
    if_neg (show ¬ 2 ^ k + 2 * k + t < 2 ^ k + k by omega),
    if_neg (show ¬ 2 ^ k + 2 * k + t < 2 ^ k + 2 * k by omega), Nat.add_sub_cancel_left]

theorem blum_F (k : ℕ) : (bsel k).F Finset.univ (blum k) := by
  intro a _ b _ c _ p q r w hw
  have hctl : ∀ m (hm : m < 2 ^ k + 3 * k + 3), 2 ^ k ≤ m → zb w m = bctl k a.val b.val c.val p q r m := by
    intro m hm hge
    unfold zb
    rw [dif_pos hm]
    exact hw ⟨m, hm⟩ (fun i h => by
      have := congrArg Fin.val h
      have hi := i.isLt
-- github.com/jkivilin/pequalnp-related-findings · blum-3n/lean/Blum.lean · wm__gh_jkivilin_1e5d279d_11
      simp [bsel] at this
      omega)
  have hp : zb w (2 ^ k + 3 * k) = p := by
    rw [hctl (2 ^ k + 3 * k) (by omega) (by omega)]
    simp [bctl]
  have hq : zb w (2 ^ k + 3 * k + 1) = q := by
    rw [hctl (2 ^ k + 3 * k + 1) (by omega) (by omega)]
    simp [bctl]
  have hr : zb w (2 ^ k + 3 * k + 2) = r := by
    rw [hctl (2 ^ k + 3 * k + 2) (by omega) (by omega)]
    simp [bctl]
  have ha : adr k w (2 ^ k) = a.val := by
    unfold adr
    refine Eq.trans (Finset.sum_congr rfl fun t ht => ?_) (sum_bits k a.val a.isLt)
    have ht' := Finset.mem_range.1 ht
    rw [hctl (2 ^ k + t) (by omega) (by omega), bctl_a _ _ _ _ _ _ _ _ ht']
  have hb : adr k w (2 ^ k + k) = b.val := by
    unfold adr
    refine Eq.trans (Finset.sum_congr rfl fun t ht => ?_) (sum_bits k b.val b.isLt)
    have ht' := Finset.mem_range.1 ht
    rw [hctl (2 ^ k + k + t) (by omega) (by omega), bctl_b _ _ _ _ _ _ _ _ ht']
  have hc : adr k w (2 ^ k + 2 * k) = c.val := by
    unfold adr
    refine Eq.trans (Finset.sum_congr rfl fun t ht => ?_) (sum_bits k c.val c.isLt)
    have ht' := Finset.mem_range.1 ht
    rw [hctl (2 ^ k + 2 * k + t) (by omega) (by omega), bctl_c _ _ _ _ _ _ _ _ ht']
  have hx : ∀ i : Fin (2 ^ k), zb w i.val = w ((bsel k).x i) := by
    intro i
    unfold zb
    rw [dif_pos (by have := i.isLt; omega)]
    rfl
  show bval _ _ _ _ _ _ = _
  rw [hp, hq, hr, ha, hb, hc, hx, hx, hx]

/-- **Blum's floor.** A circuit over all two-input gates for Blum's function on `2 ^ k` data bits has at
least `3 * 2 ^ k - 3` gates. -/
theorem blum_floor (k s : ℕ) (h : HasBinarySize (2 ^ k + 3 * k + 3) (blum k) s) : 3 * 2 ^ k ≤ s + 3 := by
  obtain ⟨l, hnet, hcomp, hlen⟩ := of_size h
  have := blum_net (bsel k) _ Finset.univ rfl (blum k) (blum_F k) l hnet hcomp
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

end concrete


end Blum3n

/-- The same with the function written out. -/
theorem blum_floor_inline : ∀ k s : ℕ, PEqualNP.MetaComplexity.HasBinarySize (2 ^ k + 3 * k + 3) (fun z : Fin (2 ^ k + 3 * k + 3) → Bool => let b : ℕ → Bool := fun m => if h : m < 2 ^ k + 3 * k + 3 then z ⟨m, h⟩ else false; let x : ℕ → Bool := fun t => b (∑ j ∈ Finset.range k, if b (2 ^ k + t * k + j) then 2 ^ j else 0); let p := b (2 ^ k + 3 * k); let q := b (2 ^ k + 3 * k + 1); let r := b (2 ^ k + 3 * k + 2); (q && ((x 0 && x 1) || (p && (x 1 && xor (x 2) r)))) || (!q && xor (x 0) (x 1))) s → 3 * 2 ^ k ≤ s + 3 := by
  intro k s h
  refine Blum3n.blum_floor k s ?_
  convert h using 1
  funext z
  simp [Blum3n.blum, Blum3n.bval, Blum3n.adr, Blum3n.zb]

#print axioms Blum3n.blum_floor
#print axioms blum_floor_inline

-- End of blum-3n/lean/Blum.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_1e5d279d
