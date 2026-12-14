import Init

/-
  chlr-lemma42/Gap3.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_8a810fa9.
-/

set_option autoImplicit false

namespace NexpPostorder

universe u

/-- The shape of a binary expansion and the prescribed labels at its leaves. -/
inductive Leaves (α : Type u) where
  | leaf (label : α)
  | fork (left right : Leaves α)

/-- Expand a seed according to the shape, ignoring the prescribed labels. -/
def expand {α : Type u} (g : α → α × α) (seed : α) : Leaves α → Leaves α
  | .leaf _ => .leaf seed
  | .fork l r => .fork (expand g (g seed).1 l) (expand g (g seed).2 r)

/-- CHLR Algorithm 1. The inverse supplies a root label or reports a missing pair. -/
def reverse {α : Type u} (inv : α × α → Option α) :
    Leaves α → Except (α × α) α
  | .leaf a => .ok a
  | .fork l r =>
    match reverse inv l with
    | .error pair => .error pair
    | .ok a =>
      match reverse inv r with
      | .error pair => .error pair
      | .ok b =>
        match inv (a,b) with
        | none => .error (a,b)
        | some seed => .ok seed

/-- Each oracle answer is sound, and a negative answer excludes every seed. -/
def InverseSpec {α : Type u} (g : α → α × α) (inv : α × α → Option α) : Prop :=
  ∀ pair, match inv pair with
    | none => ∀ seed, g seed ≠ pair
    | some seed => g seed = pair

/-- The semantic part of CHLR Lemma 3.5, before circuit or oracle time accounting. -/
theorem reverse_spec {α : Type u} {g : α → α × α} {inv : α × α → Option α}
    (h : InverseSpec g inv) (t : Leaves α) :
    match reverse inv t with
    | .error pair => ∀ seed, g seed ≠ pair
    | .ok seed => expand g seed t = t := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr =>
    cases hl : reverse inv l with
    | error pair =>
      simpa [reverse, hl] using (by simpa [hl] using ihl : ∀ seed, g seed ≠ pair)
    | ok a =>
      cases hr : reverse inv r with
      | error pair =>
        simpa [reverse, hl, hr] using (by simpa [hr] using ihr : ∀ seed, g seed ≠ pair)
      | ok b =>
        have hleft : expand g a l = l := by simpa [hl] using ihl
        have hright : expand g b r = r := by simpa [hr] using ihr
        have hp := h (a,b)
        cases hi : inv (a,b) with
        | none =>
          have hm : ∀ seed, g seed ≠ (a,b) := by simpa [hi] using hp
          simpa [reverse, hl, hr, hi] using hm
        | some seed =>
          have hs : g seed = (a,b) := by simpa [hi] using hp
          simp [reverse, hl, hr, hi, expand, hs, hleft, hright]

theorem find_missing {α : Type u} {g : α → α × α} {inv : α × α → Option α}
    (h : InverseSpec g inv) (t : Leaves α) (hmiss : ∀ seed, expand g seed t ≠ t) :
    ∃ pair, reverse inv t = .error pair ∧ ∀ seed, g seed ≠ pair := by
  have hs := reverse_spec h t
  cases hr : reverse inv t with
  | error pair => exact ⟨pair, rfl, by simpa [hr] using hs⟩
  | ok seed => exact False.elim (hmiss seed (by simpa [hr] using hs))

end NexpPostorder

#print axioms NexpPostorder.reverse_spec
#print axioms NexpPostorder.find_missing


namespace NexpFrontier

abbrev Path := List Bool

/-- `false` is left. Descendants precede ancestors in postorder. -/
def before : Path → Path → Prop
  | [], _ => False
  | _ :: _, [] => True
  | a :: q, b :: stop => if a = b then before q stop else a = false ∧ b = true

/-- Save the left sibling at each right turn, then both children at the stop. -/
def roots : Path → List Path
  | [] => [[false], [true]]
  | false :: stop => (roots stop).map (fun q => false :: q)
  | true :: stop => [false] :: (roots stop).map (fun q => true :: q)

def Covers (rs : List Path) (q : Path) : Prop :=
  ∃ r ∈ rs, ∃ tail : Path, q = r ++ tail

private theorem covers_cons (r : Path) (rs : List Path) (q : Path) :
    Covers (r :: rs) q ↔ (∃ s : Path, q = r ++ s) ∨ Covers rs q := by
  constructor
  · rintro ⟨p, hp, s, hs⟩
    cases List.mem_cons.mp hp with
    | inl he => exact Or.inl ⟨s, he ▸ hs⟩
    | inr hm => exact Or.inr ⟨p, hm, s, hs⟩
  · rintro (⟨s, hs⟩ | ⟨p, hp, s, hs⟩)
    · exact ⟨r, List.mem_cons_self, s, hs⟩
    · exact ⟨p, List.mem_cons_of_mem r hp, s, hs⟩

private theorem covers_map (a b : Bool) (rs : List Path) (q : Path) :
    Covers (rs.map (fun r => a :: r)) (b :: q) ↔ b = a ∧ Covers rs q := by
  constructor
  · rintro ⟨r, hr, s, hs⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨(List.cons.inj hs).1, p, hp, s, (List.cons.inj hs).2⟩
  · rintro ⟨rfl, p, hp, s, hs⟩
    exact ⟨b :: p, List.mem_map.mpr ⟨p,hp,rfl⟩, s, congrArg (List.cons b) hs⟩

private theorem covers_nil_map (a : Bool) (rs : List Path) :
    ¬ Covers (rs.map (fun r => a :: r)) [] := by
  rintro ⟨r, hr, s, hs⟩
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
  simp at hs

/-- The saved subtrees cover exactly the strict prefix of the postorder. -/
theorem covers_iff_before (stop q : Path) : Covers (roots stop) q ↔ before q stop := by
  induction stop generalizing q with
  | nil =>
    cases q with
    | nil => simp [roots, before, Covers]
    | cons b q => cases b <;> simp [roots, before, Covers]
  | cons b stop ih =>
    cases b <;> cases q with
    | nil => simp [roots, before, covers_cons, covers_nil_map]
    | cons a q => cases a <;> simp [roots, before, covers_cons, covers_map, ih]

theorem roots_length_bound (stop : Path) : (roots stop).length ≤ stop.length + 2 := by
  induction stop with
  | nil => decide
  | cons b stop ih => cases b <;> simp [roots] <;> omega

theorem roots_height_bound (stop : Path) (height : Nat) (hi : stop.length < height) :
    (roots stop).length ≤ height + 1 := by
  have h := roots_length_bound stop
  omega

universe u
/-- Read a descendant label by following child edges from a saved seed. -/
def follow {α : Type u} (g : α → α × α) (a : α) : Path → α
  | [] => a
  | b :: r => follow g (if b then (g a).2 else (g a).1) r

theorem follow_append {α : Type u} (g : α → α × α) (a : α) (r s : Path) :
    follow g a (r ++ s) = follow g (follow g a r) s := by
  induction r generalizing a with
  | nil => rfl
  | cons b r ih => simp only [List.cons_append, follow, ih]

/-- Within the finite tree, an assigned parent determines both child labels. -/
def Coherent {α : Type u} (g : α → α × α) (height : Nat) (h : Path → Option α) : Prop :=
  ∀ p b a, p.length < height → h p = some a →
    h (p ++ [b]) = some (if b then (g a).2 else (g a).1)

theorem label_from_root {α : Type u} {g : α → α × α} {height : Nat}
    {h : Path → Option α} (hc : Coherent g height h) (root tail : Path) (seed : α)
    (hs : h root = some seed) (hb : (root ++ tail).length ≤ height) :
    h (root ++ tail) = some (follow g seed tail) := by
  induction tail generalizing root seed with
  | nil => simpa [follow] using hs
  | cons b tail ih =>
    have hh : root.length < height := by simp only [List.length_append, List.length_cons] at hb; omega
    have hb' : ((root ++ [b]) ++ tail).length ≤ height := by
      simpa only [List.append_assoc, List.singleton_append] using hb
    simpa only [List.append_assoc, List.singleton_append, follow] using
      ih (root ++ [b]) _ (hc root b seed hh hs) hb'

/-- The frontier labels determine the history at every vertex of the finite tree. -/
theorem history_unique {α : Type u} {g : α → α × α} {height : Nat}
    {h₀ h₁ : Path → Option α} (c₀ : Coherent g height h₀) (c₁ : Coherent g height h₁)
    (stop : Path)
    (s₀ : ∀ q, q.length ≤ height → ((∃ a, h₀ q = some a) ↔ before q stop))
    (s₁ : ∀ q, q.length ≤ height → ((∃ a, h₁ q = some a) ↔ before q stop))
    (agree : ∀ r ∈ roots stop, h₀ r = h₁ r) (q : Path) (hq : q.length ≤ height) :
    h₀ q = h₁ q := by
  by_cases hp : before q stop
  · obtain ⟨r, hr, tail, rfl⟩ := (covers_iff_before stop q).2 hp
    have hb : r.length ≤ height := by simp only [List.length_append] at hq; omega
    have hpre : before r stop := (covers_iff_before stop r).1 ⟨r, hr, [], by simp⟩
    obtain ⟨seed, hs⟩ := (s₀ r hb).2 hpre
    have hs' : h₁ r = some seed := (agree r hr).symm.trans hs
    exact (label_from_root c₀ r tail seed hs hq).trans
      (label_from_root c₁ r tail seed hs' hq).symm
  · have hn₀ : h₀ q = none := by
      cases e : h₀ q with
      | none => rfl
      | some a => exact False.elim (hp ((s₀ q hq).1 ⟨a,e⟩))
    have hn₁ : h₁ q = none := by
      cases e : h₁ q with
      | none => rfl
      | some a => exact False.elim (hp ((s₁ q hq).1 ⟨a,e⟩))
    exact hn₀.trans hn₁.symm

end NexpFrontier

#print axioms NexpFrontier.covers_iff_before
#print axioms NexpFrontier.roots_length_bound
#print axioms NexpFrontier.roots_height_bound
#print axioms NexpFrontier.follow_append
#print axioms NexpFrontier.history_unique

/-!
# CHLR Lemma 3.9: the canonical-history verifier (semantic content)

Built on two gadgets by pjscruggs, used verbatim: `NexpPostorder` (Algorithm 1 and Lemma 3.5:
`Leaves`, `expand`, `reverse`, `InverseSpec`) and `NexpFrontier` (Lemma 3.8: `Path`, `before`,
`roots`, `follow`).

Paper: Chen, Hirahara, Li, Ren, "Symmetric exponential time requires near-maximum circuit
complexity", §3. Here `g` is the circuit `C`, the tree `t : Leaves α` carries the truth table `f`
on its leaves, `inv` answers the NP-oracle queries of Algorithm 1 with the least preimage, and a
description is a pair `(stop, vals)`: the vertex `u*` where the algorithm stops and the stored
values at `roots stop` (the proper left children of the path to `u*`, then both children of `u*`).
-/

namespace NexpHistory

open NexpPostorder NexpFrontier

universe u
variable {α : Type u}

/-- The subtree at a path, if the path stays inside the tree. `false` is left. -/
def sub : Leaves α → Path → Option (Leaves α)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .fork l r, b :: q => sub (if b then r else l) q

/-- The oracle of Algorithm 1, line 4: the answer is a preimage and no smaller string is one;
a negative answer excludes every preimage. -/
def LeastSpec (lt : α → α → Prop) (g : α → α × α) (inv : α × α → Option α) : Prop :=
  ∀ pair, match inv pair with
    | none => ∀ seed, g seed ≠ pair
    | some seed => g seed = pair ∧ ∀ x, lt x seed → g x ≠ pair

/-- Any two strings are comparable. -/
def Tri (lt : α → α → Prop) : Prop := ∀ a b, lt a b ∨ a = b ∨ lt b a

theorem LeastSpec.inverseSpec {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma42/Gap3.lean · wm__gh_jkivilin_8a810fa9_1
    (h : LeastSpec lt g inv) : InverseSpec g inv := by
  intro pair
  have := h pair
  cases hi : inv pair with
  | none => simpa [hi] using this
  | some s => rw [hi] at this; exact this.1

/-- `Eval` of Lemma 3.8: the value of the history at a vertex, read off the description by
walking down the path to the stop vertex. A vertex in a saved left subtree, or below a child of
the stop vertex, gets its value by following child edges from the saved value; every other
vertex is unassigned. -/
def evalD (g : α → α × α) : Path → List α → Path → Option α
  | [], vals, q =>
    match vals, q with
    | [a, _], false :: tail => some (follow g a tail)
    | [_, b], true :: tail => some (follow g b tail)
    | _, _ => none
  | false :: stop, vals, q =>
    match q with
    | false :: q' => evalD g stop vals q'
    | _ => none
  | true :: stop, vals, q =>
    match vals, q with
    | v :: _, false :: tail => some (follow g v tail)
    | _ :: vals', true :: q' => evalD g stop vals' q'
    | _, _ => none

/-- The checks of the verifier of Lemma 3.9 on a history `h` with stop vertex `stop`:
the stop vertex is an inner vertex; (1) assigned leaves carry the truth table; (2), (3) every
inner vertex before the stop vertex is mapped by `g` to its children and is the least such
string; (4) the children of the stop vertex form a pair with no preimage; (5) every vertex at or
after the stop vertex is unassigned. -/
structure Checks (g : α → α × α) (lt : α → α → Prop) (t : Leaves α) (stop : Path)
    (h : Path → Option α) : Prop where
  stopFork : ∃ l r, sub t stop = some (.fork l r)
  leaves : ∀ q a, sub t q = some (.leaf a) → before q stop → h q = some a
  inner : ∀ q l r, sub t q = some (.fork l r) → before q stop →
    ∃ v a b, h q = some v ∧ h (q ++ [false]) = some a ∧ h (q ++ [true]) = some b ∧
      g v = (a, b) ∧ ∀ x, lt x v → g x ≠ (a, b)
  fail : ∃ a b, h (stop ++ [false]) = some a ∧ h (stop ++ [true]) = some b ∧ ∀ x, g x ≠ (a, b)
  rest : ∀ q s, sub t q = some s → ¬ before q stop → h q = none

/-- The verifier accepts the description `(stop, vals)`: it has one value per saved vertex, and
the history it evaluates to passes every check. -/
def Accepts (g : α → α × α) (lt : α → α → Prop) (t : Leaves α) (stop : Path) (vals : List α) :
    Prop :=
  vals.length = (roots stop).length ∧ Checks g lt t stop (evalD g stop vals)

/-- The description of the history of Algorithm 1, computed along the post-order run: `none` if
the run never fails. -/
def desc (inv : α × α → Option α) : Leaves α → Option (Path × List α)
  | .leaf _ => none
  | .fork l r =>
    match reverse inv l with
    | .error _ => (desc inv l).map (fun d => (false :: d.1, d.2))
    | .ok a =>
      match reverse inv r with
      | .error _ => (desc inv r).map (fun d => (true :: d.1, a :: d.2))
      | .ok b =>
        match inv (a, b) with
        | none => some ([], [a, b])
        | some _ => none

end NexpHistory

namespace NexpHistory

open NexpPostorder NexpFrontier

universe u
variable {α : Type u}

private theorem wm__gh_jkivilin_8a810fa9_1 : True := trivial

theorem before_nil (q : Path) : ¬ before [] q := by
  cases q <;> simp [before]

theorem before_cons_nil (b : Bool) (q : Path) : before (b :: q) [] := by
  simp [before]

theorem before_ff (q s : Path) : before (false :: q) (false :: s) ↔ before q s := by
  simp [before]

theorem before_tt (q s : Path) : before (true :: q) (true :: s) ↔ before q s := by
  simp [before]

theorem before_ft (q s : Path) : before (false :: q) (true :: s) := by
  simp [before]

theorem before_tf (q s : Path) : ¬ before (true :: q) (false :: s) := by
  simp [before]

theorem sub_fork_cons (l r : Leaves α) (b : Bool) (q : Path) :
    sub (.fork l r) (b :: q) = sub (if b then r else l) q := rfl

theorem sub_leaf_cons (a : α) (b : Bool) (q : Path) : sub (Leaves.leaf a) (b :: q) = none := rfl

theorem sub_nil (t : Leaves α) : sub t [] = some t := by
  cases t <;> rfl

theorem sub_append (t : Leaves α) (p q : Path) :
    sub t (p ++ q) = (sub t p).bind (fun s => sub s q) := by
  induction p generalizing t with
  | nil => simp [sub_nil]
  | cons b p ih =>
    cases t with
    | leaf a => rfl
    | fork l r => exact ih _

/-- A successful step of the run: both children succeeded, and the answer is the least
preimage of their pair. -/
theorem ok_fork {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) {l r : Leaves α} {v : α} (h : reverse inv (.fork l r) = .ok v) :
    ∃ a b, reverse inv l = .ok a ∧ reverse inv r = .ok b ∧ g v = (a, b) ∧
      ∀ x, lt x v → g x ≠ (a, b) := by
  cases hl : reverse inv l with
  | error p => simp [reverse, hl] at h
  | ok a =>
    cases hr : reverse inv r with
    | error p => simp [reverse, hl, hr] at h
    | ok b =>
      have hp := hs (a, b)
      cases hi : inv (a, b) with
      | none => simp [reverse, hl, hr, hi] at h
      | some s =>
        simp [reverse, hl, hr, hi] at h
        subst h
        rw [hi] at hp
        exact ⟨a, b, rfl, rfl, hp.1, hp.2⟩

/-- Below a vertex that succeeded, every value is obtained by following child edges. -/
theorem follow_rev {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) : ∀ (s : Leaves α) (v : α), reverse inv s = .ok v →
    ∀ (tail : Path) (s' : Leaves α), sub s tail = some s' →
      reverse inv s' = .ok (follow g v tail) := by
  intro s
  induction s with
  | leaf a =>
    intro v h tail s' hsub
    cases tail with
    | nil =>
      simp only [sub_nil, Option.some.injEq] at hsub
      subst hsub
      exact h
    | cons b q => simp [sub_leaf_cons] at hsub
  | fork l r ihl ihr =>
    intro v h tail s' hsub
    cases tail with
    | nil =>
      simp only [sub_nil, Option.some.injEq] at hsub
      subst hsub
      exact h
    | cons b q =>
      obtain ⟨a, c, hl, hr, hg, -⟩ := ok_fork hs h
      rw [sub_fork_cons] at hsub
      cases b with
      | false =>
        have := ihl a hl q s' (by simpa using hsub)
        simpa [follow, hg] using this
      | true =>
        have := ihr c hr q s' (by simpa using hsub)
        simpa [follow, hg] using this

theorem reverse_leaf (inv : α × α → Option α) (a : α) : reverse inv (Leaves.leaf a) = .ok a := rfl

/-- The checks hold everywhere below a vertex that succeeded, for the followed values. -/
theorem covered {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) (s : Leaves α) (v : α) (hrev : reverse inv s = .ok v) :
    (∀ q x, sub s q = some (.leaf x) → follow g v q = x) ∧
    (∀ q l r, sub s q = some (.fork l r) →
      g (follow g v q) = (follow g v (q ++ [false]), follow g v (q ++ [true])) ∧
      ∀ y, lt y (follow g v q) →
        g y ≠ (follow g v (q ++ [false]), follow g v (q ++ [true]))) := by
  constructor
  · intro q x hq
    have := follow_rev hs s v hrev q _ hq
    rw [reverse_leaf] at this
    exact (Except.ok.inj this).symm
  · intro q l r hq
    have h1 := follow_rev hs s v hrev q _ hq
    obtain ⟨a, b, -, -, hg, hmin⟩ := ok_fork hs h1
    have e1 : follow g v (q ++ [false]) = a := by
      rw [follow_append]; simp [follow, hg]
    have e2 : follow g v (q ++ [true]) = b := by
      rw [follow_append]; simp [follow, hg]
    rw [e1, e2]
    exact ⟨hg, hmin⟩

/-- A history that passes the leaf and inner checks on a whole subtree is the run on it. -/
theorem rev_ok {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) (ht : Tri lt) : ∀ (t : Leaves α) (h : Path → Option α),
    (∀ q a, sub t q = some (.leaf a) → h q = some a) →
    (∀ q l r, sub t q = some (.fork l r) → ∃ v a b, h q = some v ∧ h (q ++ [false]) = some a ∧
      h (q ++ [true]) = some b ∧ g v = (a, b) ∧ ∀ x, lt x v → g x ≠ (a, b)) →
    ∃ v, h [] = some v ∧ reverse inv t = .ok v := by
  intro t
  induction t with
  | leaf a => intro h hl _; exact ⟨a, hl [] a rfl, rfl⟩
  | fork l r ihl ihr =>
    intro h hl hi
    obtain ⟨v, a, b, hv, ha, hb, hg, hmin⟩ := hi [] l r rfl
    obtain ⟨a', ha', hra⟩ := ihl (fun q => h (false :: q))
      (fun q x hq => hl (false :: q) x (by rw [sub_fork_cons]; simpa using hq))
      (fun q l' r' hq => hi (false :: q) l' r' (by rw [sub_fork_cons]; simpa using hq))
    obtain ⟨b', hb', hrb⟩ := ihr (fun q => h (true :: q))
      (fun q x hq => hl (true :: q) x (by rw [sub_fork_cons]; simpa using hq))
      (fun q l' r' hq => hi (true :: q) l' r' (by rw [sub_fork_cons]; simpa using hq))
    have ea : a' = a := by
      have : some a' = some a := ha'.symm.trans ha
      exact Option.some.inj this
    have eb : b' = b := by
      have : some b' = some b := hb'.symm.trans hb
      exact Option.some.inj this
    subst ea; subst eb
    refine ⟨v, hv, ?_⟩
    have hp := hs (a', b')
    cases hinv : inv (a', b') with
    | none => rw [hinv] at hp; exact absurd hg (hp v)
    | some s =>
      rw [hinv] at hp
      have : s = v := by
        rcases ht s v with h1 | h1 | h1
        · exact absurd hp.1 (hmin s h1)
        · exact h1
        · exact absurd hg (hp.2 v h1)
      subst this
      simp [reverse, hra, hrb, hinv]

/-- If the description exists, the run fails. -/
theorem desc_some_error (inv : α × α → Option α) : ∀ (t : Leaves α) (d : Path × List α),
    desc inv t = some d → ∃ pair, reverse inv t = .error pair := by
  intro t
  induction t with
  | leaf a => intro d h; simp [desc] at h
  | fork l r ihl ihr =>
    intro d h
    cases hl : reverse inv l with
    | error p => exact ⟨p, by simp [reverse, hl]⟩
    | ok a =>
      cases hr : reverse inv r with
      | error p => exact ⟨p, by simp [reverse, hl, hr]⟩
      | ok b =>
        cases hi : inv (a, b) with
        | none => exact ⟨(a, b), by simp [reverse, hl, hr, hi]⟩
        | some s => simp [desc, hl, hr, hi] at h

end NexpHistory

namespace NexpHistory

open NexpPostorder NexpFrontier

-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma42/Gap3.lean · wm__gh_jkivilin_8a810fa9_2
universe u
variable {α : Type u}

/-- Completeness: the description computed along the run is accepted. -/
theorem accepts_of_desc {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) : ∀ (t : Leaves α) (stop : Path) (vals : List α),
    desc inv t = some (stop, vals) → Accepts g lt t stop vals := by
  intro t
  induction t with
  | leaf a => intro stop vals h; simp [desc] at h
  | fork l r ihl ihr =>
    intro stop vals h
    cases hl : reverse inv l with
    | error p =>
      cases hd : desc inv l with
      | none => simp [desc, hl, hd] at h
      | some d =>
        obtain ⟨s, vs⟩ := d
        simp only [desc, hl, hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hw, hc⟩ := ihl s vs hd
        refine ⟨by simpa [roots] using hw, ?_⟩
        obtain ⟨l', r', hsf⟩ := hc.stopFork
        obtain ⟨fa, fb, hfa, hfb, hfn⟩ := hc.fail
        refine ⟨⟨l', r', by rw [sub_fork_cons]; simpa using hsf⟩, ?_, ?_,
          ⟨fa, fb, by simpa [evalD] using hfa, by simpa [evalD] using hfb, hfn⟩, ?_⟩
        · intro q a hq hb
          cases q with
          | nil => exact absurd hb (before_nil _)
          | cons c q' =>
            cases c with
            | false =>
              rw [sub_fork_cons] at hq
              have := hc.leaves q' a (by simpa using hq) ((before_ff _ _).mp hb)
              simpa [evalD] using this
            | true => exact absurd hb (before_tf _ _)
        · intro q l2 r2 hq hb
          cases q with
          | nil => exact absurd hb (before_nil _)
          | cons c q' =>
            cases c with
            | false =>
              rw [sub_fork_cons] at hq
              obtain ⟨v, a, b, h1, h2, h3, h4, h5⟩ :=
                hc.inner q' l2 r2 (by simpa using hq) ((before_ff _ _).mp hb)
              exact ⟨v, a, b, by simpa [evalD] using h1, by simpa [evalD] using h2,
                by simpa [evalD] using h3, h4, h5⟩
            | true => exact absurd hb (before_tf _ _)
        · intro q s' hq hnb
          cases q with
          | nil => simp [evalD]
          | cons c q' =>
            cases c with
            | false =>
              rw [sub_fork_cons] at hq
              have := hc.rest q' s' (by simpa using hq) (fun hb => hnb ((before_ff _ _).mpr hb))
              simpa [evalD] using this
            | true => simp [evalD]
    | ok a =>
      have cl := covered hs l a hl
      cases hr : reverse inv r with
      | error p =>
        cases hd : desc inv r with
        | none => simp [desc, hl, hr, hd] at h
        | some d =>
          obtain ⟨s, vs⟩ := d
          simp only [desc, hl, hr, hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hw, hc⟩ := ihr s vs hd
          refine ⟨by simp [roots, hw], ?_⟩
          obtain ⟨l', r', hsf⟩ := hc.stopFork
          obtain ⟨fa, fb, hfa, hfb, hfn⟩ := hc.fail
          refine ⟨⟨l', r', by rw [sub_fork_cons]; simpa using hsf⟩, ?_, ?_,
            ⟨fa, fb, by simpa [evalD] using hfa, by simpa [evalD] using hfb, hfn⟩, ?_⟩
          · intro q x hq hb
            cases q with
            | nil => exact absurd hb (before_nil _)
            | cons c q' =>
              rw [sub_fork_cons] at hq
              cases c with
              | false =>
                have := cl.1 q' x (by simpa using hq)
                simp [evalD, this]
              | true =>
                have := hc.leaves q' x (by simpa using hq) ((before_tt _ _).mp hb)
                simpa [evalD] using this
          · intro q l2 r2 hq hb
            cases q with
            | nil => exact absurd hb (before_nil _)
            | cons c q' =>
              rw [sub_fork_cons] at hq
              cases c with
              | false =>
                obtain ⟨h4, h5⟩ := cl.2 q' l2 r2 (by simpa using hq)
                exact ⟨_, _, _, by simp [evalD], by simp [evalD], by simp [evalD], h4, h5⟩
              | true =>
                obtain ⟨v, x, y, h1, h2, h3, h4, h5⟩ :=
                  hc.inner q' l2 r2 (by simpa using hq) ((before_tt _ _).mp hb)
                exact ⟨v, x, y, by simpa [evalD] using h1, by simpa [evalD] using h2,
                  by simpa [evalD] using h3, h4, h5⟩
          · intro q s' hq hnb
            cases q with
            | nil => simp [evalD]
            | cons c q' =>
              rw [sub_fork_cons] at hq
              cases c with
              | false => exact absurd (before_ft _ _) hnb
              | true =>
                have := hc.rest q' s' (by simpa using hq)
                  (fun hb => hnb ((before_tt _ _).mpr hb))
                simpa [evalD] using this
      | ok b =>
        have cr := covered hs r b hr
        cases hi : inv (a, b) with
        | some s0 => simp [desc, hl, hr, hi] at h
        | none =>
          simp only [desc, hl, hr, hi, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hno : ∀ x, g x ≠ (a, b) := by
            have := hs (a, b)
            rw [hi] at this
            exact this
          refine ⟨by simp [roots], ⟨l, r, rfl⟩, ?_, ?_,
            ⟨a, b, by simp [evalD, follow], by simp [evalD, follow], hno⟩, ?_⟩
          · intro q x hq _
            cases q with
            | nil => simp [sub] at hq
            | cons c q' =>
              rw [sub_fork_cons] at hq
              cases c with
              | false =>
                have := cl.1 q' x (by simpa using hq)
                simp [evalD, this]
              | true =>
                have := cr.1 q' x (by simpa using hq)
                simp [evalD, this]
          · intro q l2 r2 hq hb
            cases q with
            | nil => exact absurd hb (before_nil _)
            | cons c q' =>
              rw [sub_fork_cons] at hq
              cases c with
              | false =>
                obtain ⟨h4, h5⟩ := cl.2 q' l2 r2 (by simpa using hq)
                exact ⟨_, _, _, by simp [evalD], by simp [evalD], by simp [evalD], h4, h5⟩
              | true =>
                obtain ⟨h4, h5⟩ := cr.2 q' l2 r2 (by simpa using hq)
                exact ⟨_, _, _, by simp [evalD], by simp [evalD], by simp [evalD], h4, h5⟩
          · intro q s' _ hnb
            cases q with
            | nil => simp [evalD]
            | cons c q' => exact absurd (before_cons_nil _ _) hnb

end NexpHistory

namespace NexpHistory

open NexpPostorder NexpFrontier

universe u
variable {α : Type u}

/-- Soundness: an accepted description is the one computed along the run. -/
theorem desc_of_accepts {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) (ht : Tri lt) : ∀ (stop : Path) (t : Leaves α) (vals : List α),
    Accepts g lt t stop vals → desc inv t = some (stop, vals) := by
  intro stop
  induction stop with
  | nil =>
    intro t vals ⟨hw, hc⟩
    obtain ⟨l, r, hsf⟩ := hc.stopFork
    rw [sub_nil] at hsf
    obtain rfl : t = .fork l r := Option.some.inj hsf
    cases vals with
    | nil => simp [roots] at hw
    | cons a vs =>
      cases vs with
      | nil => simp [roots] at hw
      | cons b vs2 =>
        cases vs2 with
        | cons c vs3 => simp [roots] at hw
        | nil =>
          obtain ⟨a', ha', hra⟩ := rev_ok hs ht l (fun q => evalD g [] [a, b] (false :: q))
            (fun q x hq => hc.leaves (false :: q) x (by rw [sub_fork_cons]; simpa using hq)
              (before_cons_nil _ _))
            (fun q l' r' hq => hc.inner (false :: q) l' r' (by rw [sub_fork_cons]; simpa using hq)
              (before_cons_nil _ _))
          obtain ⟨b', hb', hrb⟩ := rev_ok hs ht r (fun q => evalD g [] [a, b] (true :: q))
            (fun q x hq => hc.leaves (true :: q) x (by rw [sub_fork_cons]; simpa using hq)
              (before_cons_nil _ _))
            (fun q l' r' hq => hc.inner (true :: q) l' r' (by rw [sub_fork_cons]; simpa using hq)
              (before_cons_nil _ _))
          have ea : a = a' := by simpa [evalD, follow] using ha'
          have eb : b = b' := by simpa [evalD, follow] using hb'
          subst ea; subst eb
          obtain ⟨x, y, hx, hy, hno⟩ := hc.fail
          have ex : a = x := by simpa [evalD, follow] using hx
          have ey : b = y := by simpa [evalD, follow] using hy
          subst ex; subst ey
          have hp := hs (a, b)
          cases hi : inv (a, b) with
          | some s => rw [hi] at hp; exact absurd hp.1 (hno s)
          | none => simp [desc, hra, hrb, hi]
  | cons c stop ih =>
    intro t vals ⟨hw, hc⟩
    obtain ⟨l0, r0, hsf⟩ := hc.stopFork
    obtain ⟨fa, fb, hfa, hfb, hfn⟩ := hc.fail
    cases t with
    | leaf x => simp [sub_leaf_cons] at hsf
    | fork l r =>
      rw [sub_fork_cons] at hsf
      cases c with
      | false =>
        have hacc : Accepts g lt l stop vals := by
          refine ⟨by simpa [roots] using hw, ⟨l0, r0, by simpa using hsf⟩, ?_, ?_,
            ⟨fa, fb, by simpa [evalD] using hfa, by simpa [evalD] using hfb, hfn⟩, ?_⟩
          · intro q x hq hb
            have := hc.leaves (false :: q) x (by rw [sub_fork_cons]; simpa using hq)
              ((before_ff _ _).mpr hb)
            simpa [evalD] using this
          · intro q l' r' hq hb
            obtain ⟨v, x, y, h1, h2, h3, h4, h5⟩ := hc.inner (false :: q) l' r'
              (by rw [sub_fork_cons]; simpa using hq) ((before_ff _ _).mpr hb)
            exact ⟨v, x, y, by simpa [evalD] using h1, by simpa [evalD] using h2,
              by simpa [evalD] using h3, h4, h5⟩
          · intro q s' hq hnb
            have := hc.rest (false :: q) s' (by rw [sub_fork_cons]; simpa using hq)
              (fun hb => hnb ((before_ff _ _).mp hb))
            simpa [evalD] using this
        have hd := ih l vals hacc
        obtain ⟨p, hp⟩ := desc_some_error inv l _ hd
        simp [desc, hp, hd]
      | true =>
        cases vals with
        | nil => simp [roots] at hw
        | cons v vals' =>
          obtain ⟨a', ha', hra⟩ := rev_ok hs ht l
            (fun q => evalD g (true :: stop) (v :: vals') (false :: q))
            (fun q x hq => hc.leaves (false :: q) x (by rw [sub_fork_cons]; simpa using hq)
              (before_ft _ _))
            (fun q l' r' hq => hc.inner (false :: q) l' r' (by rw [sub_fork_cons]; simpa using hq)
              (before_ft _ _))
          have ev : v = a' := by simpa [evalD, follow] using ha'
          subst ev
          have hacc : Accepts g lt r stop vals' := by
            refine ⟨by simpa [roots] using hw, ⟨l0, r0, by simpa using hsf⟩, ?_, ?_,
              ⟨fa, fb, by simpa [evalD] using hfa, by simpa [evalD] using hfb, hfn⟩, ?_⟩
            · intro q x hq hb
              have := hc.leaves (true :: q) x (by rw [sub_fork_cons]; simpa using hq)
                ((before_tt _ _).mpr hb)
-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma42/Gap3.lean · wm__gh_jkivilin_8a810fa9_3
              simpa [evalD] using this
            · intro q l' r' hq hb
              obtain ⟨w, x, y, h1, h2, h3, h4, h5⟩ := hc.inner (true :: q) l' r'
                (by rw [sub_fork_cons]; simpa using hq) ((before_tt _ _).mpr hb)
              exact ⟨w, x, y, by simpa [evalD] using h1, by simpa [evalD] using h2,
                by simpa [evalD] using h3, h4, h5⟩
            · intro q s' hq hnb
              have := hc.rest (true :: q) s' (by rw [sub_fork_cons]; simpa using hq)
                (fun hb => hnb ((before_tt _ _).mp hb))
              simpa [evalD] using this
          have hd := ih r vals' hacc
          obtain ⟨p, hp⟩ := desc_some_error inv r _ hd
          simp [desc, hra, hp, hd]

/-- **CHLR Lemma 3.9, semantic content.** The verifier accepts a description exactly when it is
the description of the history of Algorithm 1 run with least-preimage answers. -/
theorem lemma39 {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) (ht : Tri lt) (t : Leaves α) (stop : Path) (vals : List α) :
    Accepts g lt t stop vals ↔ desc inv t = some (stop, vals) :=
  ⟨desc_of_accepts hs ht stop t vals, accepts_of_desc hs t stop vals⟩

/-- The accepted description is unique. -/
theorem accepts_unique {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) (ht : Tri lt) (t : Leaves α) {stop stop' : Path}
    {vals vals' : List α} (h : Accepts g lt t stop vals) (h' : Accepts g lt t stop' vals') :
    stop = stop' ∧ vals = vals' := by
  have e := (desc_of_accepts hs ht stop t vals h).symm.trans (desc_of_accepts hs ht stop' t vals' h')
  simpa using e

/-- The run fails exactly when a description exists, and it returns the pair stored at the two
children of the stop vertex. -/
theorem desc_error {g : α → α × α} (inv : α × α → Option α) : ∀ (t : Leaves α),
    (∀ pair, reverse inv t = .error pair → ∃ stop vals a b, desc inv t = some (stop, vals) ∧
      evalD g stop vals (stop ++ [false]) = some a ∧ evalD g stop vals (stop ++ [true]) = some b ∧
      pair = (a, b)) := by
  intro t
  induction t with
  | leaf a => intro pair h; simp [reverse] at h
  | fork l r ihl ihr =>
    intro pair h
    cases hl : reverse inv l with
    | error p =>
      have hp : pair = p := by simpa [reverse, hl] using h.symm
      subst hp
      obtain ⟨s, vs, a, b, hd, ha, hb, he⟩ := ihl pair hl
      exact ⟨false :: s, vs, a, b, by simp [desc, hl, hd], by simpa [evalD] using ha,
        by simpa [evalD] using hb, he⟩
    | ok a =>
      cases hr : reverse inv r with
      | error p =>
        have hp : pair = p := by simpa [reverse, hl, hr] using h.symm
        subst hp
        obtain ⟨s, vs, x, y, hd, hx, hy, he⟩ := ihr pair hr
        exact ⟨true :: s, a :: vs, x, y, by simp [desc, hl, hr, hd], by simpa [evalD] using hx,
          by simpa [evalD] using hy, he⟩
      | ok b =>
        cases hi : inv (a, b) with
        | some s => simp [reverse, hl, hr, hi] at h
        | none =>
          have hp : pair = (a, b) := by simpa [reverse, hl, hr, hi] using h.symm
          exact ⟨[], [a, b], a, b, by simp [desc, hl, hr, hi], by simp [evalD, follow],
            by simp [evalD, follow], hp⟩

/-- Acceptance implies that the run fails at the pair read off the description, and that this
pair has no preimage. -/
theorem accepts_failed_pair {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) (ht : Tri lt) (t : Leaves α) (stop : Path) (vals : List α)
    (h : Accepts g lt t stop vals) :
    ∃ a b, evalD g stop vals (stop ++ [false]) = some a ∧
      evalD g stop vals (stop ++ [true]) = some b ∧
      reverse inv t = .error (a, b) ∧ ∀ x, g x ≠ (a, b) := by
  have hd := desc_of_accepts hs ht stop t vals h
  obtain ⟨pair, hp⟩ := desc_some_error inv t _ hd
  obtain ⟨stop', vals', a, b, hd', ha, hb, he⟩ := desc_error (g := g) inv t pair hp
  rw [hd] at hd'
  simp only [Option.some.injEq, Prod.mk.injEq] at hd'
  obtain ⟨rfl, rfl⟩ := hd'
  subst he
  obtain ⟨x, y, hx, hy, hno⟩ := h.2.fail
  have ex : a = x := Option.some.inj (ha.symm.trans hx)
  have ey : b = y := Option.some.inj (hb.symm.trans hy)
  subst ex; subst ey
  exact ⟨a, b, ha, hb, hp, hno⟩

/-- An accepted description exists exactly when the run fails. -/
theorem exists_accepted_iff {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) (ht : Tri lt) (t : Leaves α) :
    (∃ stop vals, Accepts g lt t stop vals) ↔ ∃ pair, reverse inv t = .error pair := by
  constructor
  · rintro ⟨stop, vals, h⟩
    exact desc_some_error inv t _ (desc_of_accepts hs ht stop t vals h)
  · rintro ⟨pair, hp⟩
    obtain ⟨stop, vals, -, -, hd, -, -, -⟩ := desc_error (g := g) inv t pair hp
    exact ⟨stop, vals, accepts_of_desc hs t stop vals hd⟩

/-- For a hard truth table (no seed expands to `t`), exactly one description is accepted. -/
theorem hard_table {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) (ht : Tri lt) (t : Leaves α) (hmiss : ∀ seed, expand g seed t ≠ t) :
    ∃ stop vals, Accepts g lt t stop vals ∧
      ∀ stop' vals', Accepts g lt t stop' vals' → stop' = stop ∧ vals' = vals := by
  obtain ⟨pair, hp, -⟩ := find_missing hs.inverseSpec t hmiss
  obtain ⟨stop, vals, h⟩ := (exists_accepted_iff hs ht t).mpr ⟨pair, hp⟩
  exact ⟨stop, vals, h, fun stop' vals' h' => accepts_unique hs ht t h' h⟩

end NexpHistory

#print axioms NexpHistory.lemma39
#print axioms NexpHistory.accepts_unique
#print axioms NexpHistory.accepts_failed_pair
#print axioms NexpHistory.exists_accepted_iff
#print axioms NexpHistory.hard_table

/-! Links to the notions of the Frontier gadget. -/

namespace NexpHistory

open NexpPostorder NexpFrontier

universe u
variable {α : Type u}

private theorem wm__gh_jkivilin_8a810fa9_3 : True := trivial

theorem before_append (q' : Path) : ∀ (q stop : Path), before q stop → before (q ++ q') stop := by
  intro q
  induction q with
  | nil => intro stop h; exact absurd h (before_nil _)
  | cons a q ih =>
    intro stop h
    cases stop with
    | nil => exact before_cons_nil _ _
    | cons b s =>
      by_cases hab : a = b
      · subst hab
        have h' : before q s := by simpa [before] using h
        simpa [before] using ih s h'
      · have h' : a = false ∧ b = true := by simpa [before, hab] using h
        simp [before, h'.1, h'.2]

/-- The evaluated history is assigned exactly on the vertices before the stop vertex
(the hypotheses `s₀`, `s₁` of the gadget's `history_unique`). -/
theorem evalD_assigned_iff (g : α → α × α) : ∀ (stop : Path) (vals : List α) (q : Path),
    vals.length = (roots stop).length → ((∃ a, evalD g stop vals q = some a) ↔ before q stop) := by
  intro stop
  induction stop with
  | nil =>
    intro vals q hw
    cases vals with
    | nil => simp [roots] at hw
    | cons a vs =>
      cases vs with
      | nil => simp [roots] at hw
      | cons b vs2 =>
        cases vs2 with
        | cons c vs3 => simp [roots] at hw
        | nil =>
          cases q with
          | nil => simp [evalD, before]
          | cons c q' => cases c <;> simp [evalD, before]
  | cons c stop ih =>
    intro vals q hw
    cases c with
    | false =>
      cases q with
      | nil => simp [evalD, before]
      | cons d q' =>
        cases d with
        | false =>
          have := ih vals q' (by simpa [roots] using hw)
          simpa [evalD, before] using this
        | true => simp [evalD, before]
    | true =>
      cases vals with
      | nil => simp [roots] at hw
      | cons v vals' =>
        cases q with
        | nil => simp [evalD, before]
        | cons d q' =>
          cases d with
          | false => simp [evalD, before]
          | true =>
            have := ih vals' q' (by simpa [roots] using hw)
            simpa [evalD, before] using this

/-- The description stores exactly the values of the history at the gadget's `roots`. -/
theorem evalD_roots (g : α → α × α) : ∀ (stop : Path) (vals : List α),
    vals.length = (roots stop).length → (roots stop).map (evalD g stop vals) = vals.map some := by
  intro stop
  induction stop with
  | nil =>
    intro vals hw
    cases vals with
    | nil => simp [roots] at hw
    | cons a vs =>
      cases vs with
      | nil => simp [roots] at hw
      | cons b vs2 =>
        cases vs2 with
        | cons c vs3 => simp [roots] at hw
        | nil => simp [roots, evalD, follow]
  | cons c stop ih =>
    intro vals hw
    cases c with
    | false =>
      have := ih vals (by simpa [roots] using hw)
      simpa [roots, List.map_map, Function.comp_def, evalD] using this
    | true =>
      cases vals with
      | nil => simp [roots] at hw
      | cons v vals' =>
        have := ih vals' (by simpa [roots] using hw)
        simpa [roots, List.map_map, Function.comp_def, evalD, follow] using this

/-- The evaluated history is coherent in the gadget's sense, at every height. -/
theorem evalD_coherent (g : α → α × α) (height : Nat) : ∀ (stop : Path) (vals : List α),
    Coherent g height (evalD g stop vals) := by
  intro stop
  induction stop with
  | nil =>
    intro vals p b a _ h
    cases vals with
    | nil => simp [evalD] at h
    | cons x vs =>
      cases vs with
      | nil => simp [evalD] at h
      | cons y vs2 =>
        cases vs2 with
        | cons z vs3 => simp [evalD] at h
        | nil =>
          cases p with
          | nil => simp [evalD] at h
          | cons d p' =>
            cases d <;> simp [evalD] at h <;> subst h <;>
              simp [evalD, follow_append, follow]
  | cons c stop ih =>
    intro vals p b a hp h
    cases c with
    | false =>
      cases p with
      | nil => simp [evalD] at h
      | cons d p' =>
        cases d with
        | false =>
          have := ih vals p' b a (by simp at hp; omega) (by simpa [evalD] using h)
          simpa [evalD] using this
        | true => simp [evalD] at h
    | true =>
      cases vals with
      | nil => simp [evalD] at h
      | cons v vals' =>
        cases p with
        | nil => simp [evalD] at h
-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma42/Gap3.lean · wm__gh_jkivilin_8a810fa9_4
        | cons d p' =>
          cases d with
          | false =>
            simp [evalD] at h
            subst h
            simp [evalD, follow_append, follow]
          | true =>
            have := ih vals' p' b a (by simp at hp; omega) (by simpa [evalD] using h)
            simpa [evalD] using this

/-- The accepted history is the run: at every vertex before the stop vertex it stores the value
Algorithm 1 computes for that subtree. -/
theorem accepts_run {lt : α → α → Prop} {g : α → α × α} {inv : α × α → Option α}
    (hs : LeastSpec lt g inv) (ht : Tri lt) (t : Leaves α) (stop : Path) (vals : List α)
    (h : Accepts g lt t stop vals) (q : Path) (s : Leaves α) (hq : sub t q = some s)
    (hb : before q stop) : ∃ v, evalD g stop vals q = some v ∧ reverse inv s = .ok v := by
  obtain ⟨v, hv, hr⟩ := rev_ok hs ht s (fun q' => evalD g stop vals (q ++ q'))
    (fun q' a hq' => h.2.leaves (q ++ q') a (by rw [sub_append, hq]; exact hq')
      (before_append q' q stop hb))
    (fun q' l r hq' => by
      obtain ⟨v, a, b, h1, h2, h3, h4, h5⟩ := h.2.inner (q ++ q') l r
        (by rw [sub_append, hq]; exact hq') (before_append q' q stop hb)
      exact ⟨v, a, b, h1, by simpa [List.append_assoc] using h2,
        by simpa [List.append_assoc] using h3, h4, h5⟩)
  exact ⟨v, by simpa using hv, hr⟩

end NexpHistory

#print axioms NexpHistory.evalD_assigned_iff
#print axioms NexpHistory.evalD_roots
#print axioms NexpHistory.evalD_coherent
#print axioms NexpHistory.accepts_run

/-!
# CHLR Lemma 4.2: the selector (semantic content)

Given two candidate descriptions, at least one of which the verifier of Lemma 3.9 accepts, the
selector returns an accepted one. It uses only the two evaluated histories, the truth table on
the leaves, the circuit `g` and comparisons under `lt`: no oracle.
-/

namespace NexpSelector

open NexpPostorder NexpFrontier NexpHistory

universe u
variable {α : Type u}

/-- The walk of the selector from a vertex with subtree `s`, on two histories read relative to
that vertex. `true` means: choose the first history.

* At a leaf, the history that carries the truth-table label wins.
* At an inner vertex where both are assigned: if both values have the same image under `g`, the
  smaller one wins; otherwise descend.
* Where exactly one is assigned: if its value is mapped by `g` to the pair the other history
  stores at the two children, the assigned one wins; otherwise descend.
* Descend to the left child if the histories differ there, else to the right child. -/
def walk [DecidableEq α] (g : α → α × α) (lt : α → α → Prop) [DecidableRel lt] :
    Leaves α → (Path → Option α) → (Path → Option α) → Bool
  | .leaf a, h, _ => decide (h [] = some a)
  | .fork l r, h, k =>
    let down : Bool :=
      if h [false] ≠ k [false] then walk g lt l (fun q => h (false :: q)) (fun q => k (false :: q))
      else walk g lt r (fun q => h (true :: q)) (fun q => k (true :: q))
    match h [], k [] with
    | some v, some w => if g v = g w then decide (lt v w) else down
    | some v, none =>
      if k [false] = some (g v).1 ∧ k [true] = some (g v).2 then true else down
    | none, some w =>
      if h [false] = some (g w).1 ∧ h [true] = some (g w).2 then false else down
    | none, none => down

/-- A history that passes the leaf and inner checks of Lemma 3.9 on a whole subtree. -/
structure Full (g : α → α × α) (lt : α → α → Prop) (s : Leaves α) (h : Path → Option α) : Prop where
  leaves : ∀ q a, sub s q = some (.leaf a) → h q = some a
  inner : ∀ q l r, sub s q = some (.fork l r) → ∃ v a b, h q = some v ∧ h (q ++ [false]) = some a ∧
    h (q ++ [true]) = some b ∧ g v = (a, b) ∧ ∀ x, lt x v → g x ≠ (a, b)

/-- A history in which an assigned vertex determines both children. -/
def Coh (g : α → α × α) (k : Path → Option α) : Prop :=
  ∀ p b a, k p = some a → k (p ++ [b]) = some (if b then (g a).2 else (g a).1)

private theorem wm__gh_jkivilin_8a810fa9_4 : True := trivial

theorem Full.left {g : α → α × α} {lt : α → α → Prop} {l r : Leaves α} {h : Path → Option α}
    (hf : Full g lt (.fork l r) h) : Full g lt l (fun q => h (false :: q)) :=
  ⟨fun q a hq => hf.leaves (false :: q) a (by rw [sub_fork_cons]; simpa using hq),
   fun q l' r' hq => hf.inner (false :: q) l' r' (by rw [sub_fork_cons]; simpa using hq)⟩

theorem Full.right {g : α → α × α} {lt : α → α → Prop} {l r : Leaves α} {h : Path → Option α}
    (hf : Full g lt (.fork l r) h) : Full g lt r (fun q => h (true :: q)) :=
  ⟨fun q a hq => hf.leaves (true :: q) a (by rw [sub_fork_cons]; simpa using hq),
   fun q l' r' hq => hf.inner (true :: q) l' r' (by rw [sub_fork_cons]; simpa using hq)⟩

theorem Coh.child {g : α → α × α} {k : Path → Option α} (hk : Coh g k) (c : Bool) :
    Coh g (fun q => k (c :: q)) := fun p b a h => hk (c :: p) b a h

/-- **The walk chooses a full history** against any coherent history that differs from it at the
starting vertex, whichever is given first. -/
theorem walk_full [DecidableEq α] {g : α → α × α} {lt : α → α → Prop} [DecidableRel lt]
    (ht : Tri lt) : ∀ (s : Leaves α) (h k : Path → Option α), Full g lt s h → Coh g k →
    h [] ≠ k [] → walk g lt s h k = true ∧ walk g lt s k h = false := by
  intro s
  induction s with
  | leaf a =>
    intro h k hf _ hne
    have ha : h [] = some a := hf.leaves [] a rfl
    refine ⟨by simp [walk, ha], ?_⟩
    have : k [] ≠ some a := fun e => hne (ha.trans e.symm)
    simp [walk, this]
  | fork l r ihl ihr =>
    intro h k hf hk hne
    obtain ⟨v, a, b, hv, ha, hb, hg, hmin⟩ := hf.inner [] l r rfl
    have ha' : h [false] = some a := ha
    have hb' : h [true] = some b := hb
    have hga : (g v).1 = a := by rw [hg]
    have hgb : (g v).2 = b := by rw [hg]
    -- descending is right as soon as some child differs
    have down : (h [false] ≠ k [false] ∨ h [true] ≠ k [true]) →
        (if h [false] ≠ k [false] then
            walk g lt l (fun q => h (false :: q)) (fun q => k (false :: q))
          else walk g lt r (fun q => h (true :: q)) (fun q => k (true :: q))) = true ∧
        (if k [false] ≠ h [false] then
            walk g lt l (fun q => k (false :: q)) (fun q => h (false :: q))
          else walk g lt r (fun q => k (true :: q)) (fun q => h (true :: q))) = false := by
      intro hd
      by_cases hL : h [false] = k [false]
      · have hR : h [true] ≠ k [true] := by
          rcases hd with hd | hd
          · exact absurd hL hd
          · exact hd
        have := ihr _ _ hf.right (hk.child true) hR
        simp only [hL, ne_eq, not_true_eq_false, ite_false]
        exact this
      · have := ihl _ _ hf.left (hk.child false) hL
        have hL' : k [false] ≠ h [false] := fun e => hL e.symm
        simp only [ne_eq, hL, not_false_eq_true, ite_true, hL']
        exact this
    cases hkv : k [] with
    | none =>
      by_cases htest : k [false] = some (g v).1 ∧ k [true] = some (g v).2
      · simp [walk, hv, hkv, htest]
      · have hd : h [false] ≠ k [false] ∨ h [true] ≠ k [true] := by
          by_cases hL : h [false] = k [false]
          · right
            intro hR
            exact htest ⟨by rw [← hL, ha', hga], by rw [← hR, hb', hgb]⟩
          · exact Or.inl hL
        obtain ⟨d1, d2⟩ := down hd
        simp only [walk, hv, hkv, htest, ite_false]
        exact ⟨d1, d2⟩
    | some w =>
      have hvw : v ≠ w := by
        intro e
        apply hne
        rw [hv, hkv, e]
      by_cases hgw : g v = g w
      · have h1 : lt v w := by
          rcases ht v w with h1 | h1 | h1
          · exact h1
          · exact absurd h1 hvw
          · exact absurd (hgw.symm.trans hg) (hmin w h1)
        have h2 : ¬ lt w v := fun h2 => hmin w h2 (hgw.symm.trans hg)
        simp [walk, hv, hkv, hgw, h1, h2]
      · have kc1 : k [false] = some (g w).1 := hk [] false w hkv
        have kc2 : k [true] = some (g w).2 := hk [] true w hkv
        have hd : h [false] ≠ k [false] ∨ h [true] ≠ k [true] := by
          by_cases hL : h [false] = k [false]
          · right
            intro hR
            apply hgw
            have e1 : (g v).1 = (g w).1 := by
              have := ha'.symm.trans (hL.trans kc1)
              rw [hga]; exact Option.some.inj this
            have e2 : (g v).2 = (g w).2 := by
              have := hb'.symm.trans (hR.trans kc2)
              rw [hgb]; exact Option.some.inj this
            exact Prod.ext e1 e2
          · exact Or.inl hL
        obtain ⟨d1, d2⟩ := down hd
        have hgw' : ¬ g w = g v := fun e => hgw e.symm
        simp only [walk, hv, hkv, hgw, hgw', ite_false]
        exact ⟨d1, d2⟩

end NexpSelector

namespace NexpSelector

open NexpPostorder NexpFrontier NexpHistory

universe u
variable {α : Type u}

/-- The walk started at the stop vertex of a correct history: that history is unassigned there,
its two children are fully correct and form a pair without preimage. -/
theorem walk_stop [DecidableEq α] {g : α → α × α} {lt : α → α → Prop} [DecidableRel lt]
    (ht : Tri lt) (l r : Leaves α) (h k : Path → Option α) (w a b : α)
    (hn : h [] = none) (hkw : k [] = some w) (ha : h [false] = some a) (hb : h [true] = some b)
    (hno : ∀ x, g x ≠ (a, b)) (hl : Full g lt l (fun q => h (false :: q)))
    (hr : Full g lt r (fun q => h (true :: q))) (hk : Coh g k) :
    walk g lt (.fork l r) h k = true ∧ walk g lt (.fork l r) k h = false := by
  have kc1 : k [false] = some (g w).1 := hk [] false w hkw
  have kc2 : k [true] = some (g w).2 := hk [] true w hkw
  have htest : ¬ (h [false] = some (g w).1 ∧ h [true] = some (g w).2) := by
    rintro ⟨e1, e2⟩
    apply hno w
    have x1 : (g w).1 = a := Option.some.inj (e1.symm.trans ha)
    have x2 : (g w).2 = b := Option.some.inj (e2.symm.trans hb)
    exact Prod.ext x1 x2
  by_cases hL : h [false] = k [false]
  · have hR : h [true] ≠ k [true] := by
      intro hR
      exact htest ⟨hL.trans kc1, hR.trans kc2⟩
    obtain ⟨d1, d2⟩ := walk_full ht r _ _ hr (hk.child true) hR
    have htest' : ¬ (k [false] = some (g w).1 ∧ h [true] = some (g w).2) := by
      rw [← hL]; exact htest
    simp only [walk, hn, hkw, hL, htest', ite_false, ne_eq, not_true_eq_false]
    exact ⟨d1, d2⟩
  · obtain ⟨d1, d2⟩ := walk_full ht l _ _ hl (hk.child false) hL
    have hL' : k [false] ≠ h [false] := fun e => hL e.symm
    simp only [walk, hn, hkw, htest, ite_false, ne_eq, hL, not_false_eq_true, ite_true, hL']
    exact ⟨d1, d2⟩

instance decBefore : (q s : Path) → Decidable (before q s)
  | [], s => isFalse (before_nil s)
  | b :: q, [] => isTrue (before_cons_nil b q)
  | a :: q, b :: s =>
    if h : a = b then
      match decBefore q s with
      | isTrue hb => isTrue (by simp [before, h, hb])
      | isFalse hb => isFalse (by simp [before, h, hb])
    else
      if h2 : a = false ∧ b = true then isTrue (by simp [before, h2])
      else isFalse (by cases a <;> cases b <;> simp_all [before])

theorem before_irrefl : ∀ p : Path, ¬ before p p := by
  intro p
  induction p with
  | nil => exact before_nil _
  | cons a p ih => simpa [before] using ih

theorem before_total : ∀ p q : Path, p ≠ q → before p q ∨ before q p := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => exact absurd rfl h
    | cons b q => exact Or.inr (before_cons_nil _ _)
  | cons a p ih =>
    intro q h
    cases q with
-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma42/Gap3.lean · wm__gh_jkivilin_8a810fa9_5
    | nil => exact Or.inl (before_cons_nil _ _)
    | cons b q =>
      by_cases hab : a = b
      · subst hab
        have : p ≠ q := fun e => h (by rw [e])
        rcases ih q this with h1 | h1
        · exact Or.inl (by simpa [before] using h1)
        · exact Or.inr (by simpa [before] using h1)
      · cases a <;> cases b <;> simp_all [before]

private theorem wm__gh_jkivilin_8a810fa9_5 : True := trivial

theorem before_child (c : Bool) : ∀ u : Path, before (u ++ [c]) u := by
  intro u
  induction u with
  | nil => exact before_cons_nil _ _
  | cons a u ih => simpa [before] using ih

theorem roots_before (stop r : Path) (hr : r ∈ roots stop) : before r stop :=
  (covers_iff_before stop r).mp ⟨r, hr, [], by simp⟩

/-- The saved vertices of an inner stop vertex are vertices of the tree. -/
theorem roots_sub : ∀ (stop : Path) (t : Leaves α) (l r : Leaves α),
    sub t stop = some (.fork l r) → ∀ x ∈ roots stop, ∃ s, sub t x = some s := by
  intro stop
  induction stop with
  | nil =>
    intro t l r h x hx
    rw [sub_nil] at h
    obtain rfl : t = .fork l r := Option.some.inj h
    simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨l, rfl⟩
    · exact ⟨r, rfl⟩
  | cons c stop ih =>
    intro t l r h x hx
    cases t with
    | leaf a => simp [sub_leaf_cons] at h
    | fork tl tr =>
      rw [sub_fork_cons] at h
      cases c with
      | false =>
        simp only [roots, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨s, hs⟩ := ih tl l r (by simpa using h) y hy
        exact ⟨s, by rw [sub_fork_cons]; simpa using hs⟩
      | true =>
        simp only [roots, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨y, hy, rfl⟩
        · exact ⟨tl, rfl⟩
        · obtain ⟨s, hs⟩ := ih tr l r (by simpa using h) y hy
          exact ⟨s, by rw [sub_fork_cons]; simpa using hs⟩

/-- An accepted history is full on the subtree of every vertex before its stop vertex. -/
theorem full_at {lt : α → α → Prop} {g : α → α × α} (t : Leaves α) (stop : Path) (vals : List α)
    (h : Accepts g lt t stop vals) (u : Path) (s : Leaves α) (hu : sub t u = some s)
    (hb : before u stop) : Full g lt s (fun q => evalD g stop vals (u ++ q)) := by
  refine ⟨fun q a hq => h.2.leaves (u ++ q) a (by rw [sub_append, hu]; exact hq)
    (before_append q u stop hb), fun q l r hq => ?_⟩
  obtain ⟨v, a, b, h1, h2, h3, h4, h5⟩ := h.2.inner (u ++ q) l r
    (by rw [sub_append, hu]; exact hq) (before_append q u stop hb)
  exact ⟨v, a, b, h1, by simpa [List.append_assoc] using h2,
    by simpa [List.append_assoc] using h3, h4, h5⟩

theorem coh_at (g : α → α × α) (stop : Path) (vals : List α) (u : Path) :
    Coh g (fun q => evalD g stop vals (u ++ q)) := by
  intro p b a h
  have := evalD_coherent g ((u ++ p).length + 1) stop vals (u ++ p) b a (by omega) h
  simpa [List.append_assoc] using this

end NexpSelector

namespace NexpSelector

open NexpPostorder NexpFrontier NexpHistory

universe u
variable {α : Type u}

theorem ifp {c : Prop} [Decidable c] {β : Sort _} {a b : β} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ifn {c : Prop} [Decidable c] {β : Sort _} {a b : β} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

def isFork : Option (Leaves α) → Bool
  | some (.fork _ _) => true
  | _ => false

theorem isFork_iff (o : Option (Leaves α)) : isFork o = true ↔ ∃ l r, o = some (.fork l r) := by
  cases o with
  | none => exact ⟨fun h => by simp [isFork] at h, fun ⟨l, r, h⟩ => by simp at h⟩
  | some s =>
    cases s with
    | leaf a => exact ⟨fun h => by simp [isFork] at h, fun ⟨l, r, h⟩ => by simp at h⟩
    | fork l r => exact ⟨fun _ => ⟨l, r, rfl⟩, fun _ => rfl⟩

/-- The parse test: the right number of values, and the stop vertex is an inner vertex. -/
def Parses (t : Leaves α) (s : Path) (v : List α) : Prop :=
  v.length = (roots s).length ∧ isFork (sub t s) = true

instance (t : Leaves α) (s : Path) (v : List α) : Decidable (Parses t s v) := by
  unfold Parses; exact inferInstance

/-- Where the walk starts: the earlier stop vertex if the stop vertices differ, otherwise the
first saved vertex with different values (if any). -/
def start [DecidableEq α] (g : α → α × α) (s1 : Path) (v1 : List α) (s2 : Path) (v2 : List α) :
    Option Path :=
  if s1 = s2 then (roots s1).find? (fun r => decide (evalD g s1 v1 r ≠ evalD g s2 v2 r))
  else if before s1 s2 then some s1 else some s2

def walkO [DecidableEq α] (g : α → α × α) (lt : α → α → Prop) [DecidableRel lt]
    (h k : Path → Option α) : Option (Leaves α) → Bool
  | none => true
  | some s => walk g lt s h k

def pickAt [DecidableEq α] (g : α → α × α) (lt : α → α → Prop) [DecidableRel lt] (t : Leaves α)
    (s1 : Path) (v1 : List α) (s2 : Path) (v2 : List α) : Option Path → Bool
  | none => true
  | some u => walkO g lt (fun q => evalD g s1 v1 (u ++ q)) (fun q => evalD g s2 v2 (u ++ q))
      (sub t u)

/-- `true`: choose the first description. -/
def pick [DecidableEq α] (g : α → α × α) (lt : α → α → Prop) [DecidableRel lt] (t : Leaves α)
    (s1 : Path) (v1 : List α) (s2 : Path) (v2 : List α) : Bool :=
  if Parses t s1 v1 then
    (if Parses t s2 v2 then pickAt g lt t s1 v1 s2 v2 (start g s1 v1 s2 v2) else true)
  else false

/-- **The selector of Lemma 4.2.** It uses the tree `t` (the truth table), `g` and `lt` only. -/
def select [DecidableEq α] (g : α → α × α) (lt : α → α → Prop) [DecidableRel lt] (t : Leaves α)
    (d1 d2 : Path × List α) : Path × List α :=
  if pick g lt t d1.1 d1.2 d2.1 d2.2 = true then d1 else d2

theorem parses_of_accepts {g : α → α × α} {lt : α → α → Prop} {t : Leaves α} {s : Path}
    {v : List α} (h : Accepts g lt t s v) : Parses t s v :=
  ⟨h.1, (isFork_iff _).mpr h.2.stopFork⟩

theorem evalD_stop_none (g : α → α × α) (s : Path) (v : List α)
    (hlen : v.length = (roots s).length) : evalD g s v s = none := by
  cases h : evalD g s v s with
  | none => rfl
  | some x => exact absurd ((evalD_assigned_iff g s v s hlen).mp ⟨x, h⟩) (before_irrefl s)

/-- Walk from the stop vertex of the accepted description, when the other one stops later. -/
theorem key_stop [DecidableEq α] {g : α → α × α} {lt : α → α → Prop} [DecidableRel lt]
    (ht : Tri lt) (t : Leaves α) (s1 s2 : Path) (v1 v2 : List α)
    (hacc : Accepts g lt t s1 v1) (hlen : v2.length = (roots s2).length) (hb : before s1 s2)
    (s : Leaves α) (hu : sub t s1 = some s) :
    walk g lt s (fun q => evalD g s1 v1 (s1 ++ q)) (fun q => evalD g s2 v2 (s1 ++ q)) = true ∧
    walk g lt s (fun q => evalD g s2 v2 (s1 ++ q)) (fun q => evalD g s1 v1 (s1 ++ q)) = false := by
  obtain ⟨l, r, hsf⟩ := hacc.2.stopFork
  obtain rfl : s = .fork l r := Option.some.inj (hu.symm.trans hsf)
  obtain ⟨a, b, ha, hb', hno⟩ := hacc.2.fail
  obtain ⟨w, hw⟩ := (evalD_assigned_iff g s2 v2 s1 hlen).mpr hb
  have hn := evalD_stop_none g s1 v1 hacc.1
  have hl := full_at t s1 v1 hacc (s1 ++ [false]) l (by rw [sub_append, hsf]; rfl)
    (before_child false s1)
  have hr := full_at t s1 v1 hacc (s1 ++ [true]) r (by rw [sub_append, hsf]; rfl)
    (before_child true s1)
  exact walk_stop ht l r (fun q => evalD g s1 v1 (s1 ++ q)) (fun q => evalD g s2 v2 (s1 ++ q))
    w a b (by simpa using hn) (by simpa using hw) ha hb' hno
    (by simpa [List.append_assoc] using hl) (by simpa [List.append_assoc] using hr)
    (coh_at g s2 v2 s1)

/-- Walk from a vertex before the stop vertex of the accepted description, where the two
histories differ. -/
theorem key_before [DecidableEq α] {g : α → α × α} {lt : α → α → Prop} [DecidableRel lt]
    (ht : Tri lt) (t : Leaves α) (s1 s2 : Path) (v1 v2 : List α)
    (hacc : Accepts g lt t s1 v1) (u : Path) (hb : before u s1)
    (hne : evalD g s1 v1 u ≠ evalD g s2 v2 u) (s : Leaves α) (hu : sub t u = some s) :
    walk g lt s (fun q => evalD g s1 v1 (u ++ q)) (fun q => evalD g s2 v2 (u ++ q)) = true ∧
    walk g lt s (fun q => evalD g s2 v2 (u ++ q)) (fun q => evalD g s1 v1 (u ++ q)) = false :=
  walk_full ht s _ _ (full_at t s1 v1 hacc u s hu hb) (coh_at g s2 v2 u) (by simpa using hne)

theorem map_some_inj : ∀ (l1 l2 : List α), l1.map some = l2.map some → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 h; cases l2 with
    | nil => rfl
    | cons b l2 => simp at h
  | cons a l1 ih => intro l2 h; cases l2 with
    | nil => simp at h
    | cons b l2 =>
      simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
      rw [h.1, ih l2 h.2]

theorem map_congr_mem {β : Type _} {γ : Type _} (f k : β → γ) : ∀ (l : List β), (∀ x ∈ l, f x = k x) →
    l.map f = l.map k := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp only [List.map_cons]
    rw [h a (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- If the first description is accepted, it is chosen. -/
theorem pick_left [DecidableEq α] {g : α → α × α} {lt : α → α → Prop} [DecidableRel lt]
    (ht : Tri lt) (t : Leaves α) (s1 s2 : Path) (v1 v2 : List α)
    (hacc : Accepts g lt t s1 v1) : pick g lt t s1 v1 s2 v2 = true := by
  have hp1 : Parses t s1 v1 := parses_of_accepts hacc
  by_cases hp2 : Parses t s2 v2
  · rw [pick, ifp hp1, ifp hp2]
    by_cases hs : s1 = s2
    · subst hs
      rw [start, ifp rfl]
      generalize hf : List.find? _ _ = o
      cases o with
      | none => rfl
      | some r =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpr := List.find?_some hf
        have hne : evalD g s1 v1 r ≠ evalD g s1 v2 r := of_decide_eq_true hpr
        obtain ⟨l0, r0, hsf⟩ := hacc.2.stopFork
        obtain ⟨s, hsub⟩ := roots_sub s1 t l0 r0 hsf r hmem
        show walkO g lt _ _ (sub t r) = true
        rw [hsub]
        exact (key_before ht t s1 s1 v1 v2 hacc r (roots_before s1 r hmem) hne s hsub).1
    · rw [start, ifn hs]
      by_cases hb : before s1 s2
      · rw [ifp hb]
        obtain ⟨l0, r0, hsf⟩ := hacc.2.stopFork
        show walkO g lt _ _ (sub t s1) = true
        rw [hsf]
        exact (key_stop ht t s1 s2 v1 v2 hacc hp2.1 hb _ hsf).1
      · rw [ifn hb]
        have hb2 : before s2 s1 := by
          rcases before_total s1 s2 hs with h | h
          · exact absurd h hb
          · exact h
        obtain ⟨l0, r0, hsf⟩ := (isFork_iff _).mp hp2.2
        obtain ⟨x, hx⟩ := (evalD_assigned_iff g s1 v1 s2 hacc.1).mpr hb2
        have hne : evalD g s1 v1 s2 ≠ evalD g s2 v2 s2 := by
          rw [hx, evalD_stop_none g s2 v2 hp2.1]
          simp
        show walkO g lt _ _ (sub t s2) = true
        rw [hsf]
        exact (key_before ht t s1 s2 v1 v2 hacc s2 hb2 hne _ hsf).1
  · rw [pick, ifp hp1, ifn hp2]

/-- If the second description is accepted, it is chosen, unless the two are the same. -/
theorem pick_right [DecidableEq α] {g : α → α × α} {lt : α → α → Prop} [DecidableRel lt]
    (ht : Tri lt) (t : Leaves α) (s1 s2 : Path) (v1 v2 : List α)
    (hacc : Accepts g lt t s2 v2) :
    pick g lt t s1 v1 s2 v2 = false ∨ (s1 = s2 ∧ v1 = v2) := by
  have hp2 : Parses t s2 v2 := parses_of_accepts hacc
  by_cases hp1 : Parses t s1 v1
  · rw [pick, ifp hp1, ifp hp2]
    by_cases hs : s1 = s2
    · subst hs
      rw [start, ifp rfl]
-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma42/Gap3.lean · wm__gh_jkivilin_8a810fa9_6
      generalize hf : List.find? _ _ = o
      cases o with
      | none =>
        right
        refine ⟨rfl, ?_⟩
        have hall : ∀ x ∈ roots s1, evalD g s1 v1 x = evalD g s1 v2 x := by
          intro x hx
          have := List.find?_eq_none.mp hf x hx
          simpa using this
        have e := map_congr_mem _ _ (roots s1) hall
        rw [evalD_roots g s1 v1 hp1.1, evalD_roots g s1 v2 hp2.1] at e
        exact map_some_inj _ _ e
      | some r =>
        left
        have hmem := List.mem_of_find?_eq_some hf
        have hpr := List.find?_some hf
        have hne : evalD g s1 v1 r ≠ evalD g s1 v2 r := of_decide_eq_true hpr
        obtain ⟨l0, r0, hsf⟩ := hacc.2.stopFork
        obtain ⟨s, hsub⟩ := roots_sub s1 t l0 r0 hsf r hmem
        show walkO g lt _ _ (sub t r) = false
        rw [hsub]
        exact (key_before ht t s1 s1 v2 v1 hacc r (roots_before s1 r hmem) hne.symm s hsub).2
    · left
      rw [start, ifn hs]
      by_cases hb : before s1 s2
      · rw [ifp hb]
        obtain ⟨l0, r0, hsf⟩ := (isFork_iff _).mp hp1.2
        obtain ⟨x, hx⟩ := (evalD_assigned_iff g s2 v2 s1 hacc.1).mpr hb
        have hne : evalD g s2 v2 s1 ≠ evalD g s1 v1 s1 := by
          rw [hx, evalD_stop_none g s1 v1 hp1.1]
          simp
        show walkO g lt _ _ (sub t s1) = false
        rw [hsf]
        exact (key_before ht t s2 s1 v2 v1 hacc s1 hb hne _ hsf).2
      · rw [ifn hb]
        have hb2 : before s2 s1 := by
          rcases before_total s1 s2 hs with h | h
          · exact absurd h hb
          · exact h
        obtain ⟨l0, r0, hsf⟩ := hacc.2.stopFork
        show walkO g lt _ _ (sub t s2) = false
        rw [hsf]
        exact (key_stop ht t s2 s1 v2 v1 hacc hp1.1 hb2 _ hsf).2
  · left
    rw [pick, ifn hp1]

/-- The selector returns an accepted description whenever one of its two inputs is accepted. -/
theorem select_accepts [DecidableEq α] {g : α → α × α} {lt : α → α → Prop} [DecidableRel lt]
    (ht : Tri lt) (t : Leaves α) (d1 d2 : Path × List α)
    (h : Accepts g lt t d1.1 d1.2 ∨ Accepts g lt t d2.1 d2.2) :
    Accepts g lt t (select g lt t d1 d2).1 (select g lt t d1 d2).2 := by
  rcases h with h | h
  · rw [select, ifp (pick_left ht t d1.1 d2.1 d1.2 d2.2 h)]
    exact h
  · rcases pick_right ht t d1.1 d2.1 d1.2 d2.2 h with hp | ⟨e1, e2⟩
    · rw [select, ifn (by rw [hp]; exact Bool.false_ne_true)]
      exact h
    · have : d1 = d2 := Prod.ext e1 e2
      subst this
      have : select g lt t d1 d1 = d1 := by
        unfold select
        split <;> rfl
      rw [this]
      exact h

/-- **CHLR Lemma 4.2, semantic content.** Under the promise that one of the two inputs is the
description `D_h` of the history of Algorithm 1 run with least-preimage answers, the selector
returns `D_h`. -/
theorem lemma42 [DecidableEq α] {g : α → α × α} {lt : α → α → Prop} [DecidableRel lt]
    {inv : α × α → Option α} (hs : LeastSpec lt g inv) (ht : Tri lt) (t : Leaves α)
    (d1 d2 : Path × List α) (h : desc inv t = some d1 ∨ desc inv t = some d2) :
    desc inv t = some (select g lt t d1 d2) := by
  have hacc := select_accepts (g := g) (lt := lt) ht t d1 d2
    (h.imp (accepts_of_desc hs t d1.1 d1.2) (accepts_of_desc hs t d2.1 d2.2))
  exact desc_of_accepts hs ht _ t _ hacc

/-- The use in Theorem 4.3: under the promise, the pair stored at the two children of the
selected stop vertex is the pair Algorithm 1 fails on, and it has no preimage. -/
theorem lemma42_pair [DecidableEq α] {g : α → α × α} {lt : α → α → Prop} [DecidableRel lt]
    {inv : α × α → Option α} (hs : LeastSpec lt g inv) (ht : Tri lt) (t : Leaves α)
    (d1 d2 : Path × List α) (h : desc inv t = some d1 ∨ desc inv t = some d2) :
    ∃ a b, evalD g (select g lt t d1 d2).1 (select g lt t d1 d2).2
        ((select g lt t d1 d2).1 ++ [false]) = some a ∧
      evalD g (select g lt t d1 d2).1 (select g lt t d1 d2).2
        ((select g lt t d1 d2).1 ++ [true]) = some b ∧
      reverse inv t = .error (a, b) ∧ ∀ x, g x ≠ (a, b) :=
  accepts_failed_pair hs ht t _ _ (select_accepts (g := g) (lt := lt) ht t d1 d2
    (h.imp (accepts_of_desc hs t d1.1 d1.2) (accepts_of_desc hs t d2.1 d2.2)))

end NexpSelector

#print axioms NexpHistory.lemma39
#print axioms NexpSelector.walk_full
#print axioms NexpSelector.select_accepts
#print axioms NexpSelector.lemma42
#print axioms NexpSelector.lemma42_pair

/-! A concrete instance for the descent step of the paper's proof of Lemma 4.2: a description
that parses, stops earlier than `D_h`, is unassigned at its stop vertex where `D_h` is assigned,
and agrees with `D_h` at both children of that vertex. -/

namespace NexpSelector.Gap

open NexpPostorder NexpFrontier NexpHistory

private theorem wm__gh_jkivilin_8a810fa9_6 : True := trivial

def g0 : Bool → Bool × Bool := fun _ => (false, false)

def lt0 (a b : Bool) : Prop := a = false ∧ b = true

instance : DecidableRel lt0 := fun a b => by unfold lt0; exact inferInstance

def inv0 (p : Bool × Bool) : Option Bool := if p = (false, false) then some false else none

/-- A perfect tree of height 2. -/
def t0 : Leaves Bool :=
  .fork (.fork (.leaf false) (.leaf false)) (.fork (.leaf true) (.leaf false))

theorem least0 : LeastSpec lt0 g0 inv0 := by
  intro ⟨a, b⟩
  cases a <;> cases b <;> simp [inv0, g0, lt0]

theorem tri0 : Tri lt0 := by
  intro a b
  cases a <;> cases b <;> simp [lt0]

theorem desc0 : desc inv0 t0 = some ([true], [false, true, false]) := by
  simp [desc, reverse, t0, inv0]

theorem gap :
    desc inv0 t0 = some ([true], [false, true, false]) ∧
    Parses t0 [false] [false, false] ∧
    before [false] [true] ∧
    evalD g0 [false] [false, false] [false] = none ∧
    evalD g0 [true] [false, true, false] [false] = some false ∧
    evalD g0 [false] [false, false] [false, false] = evalD g0 [true] [false, true, false] [false, false] ∧
    evalD g0 [false] [false, false] [false, true] = evalD g0 [true] [false, true, false] [false, true] := by
  refine ⟨desc0, ?_, before_ft _ _, ?_, ?_, ?_, ?_⟩
  · simp [Parses, roots, isFork, sub, t0]
  · simp [evalD]
  · simp [evalD, follow]
  · simp [evalD, follow, g0]
  · simp [evalD, follow, g0]

/-- The selector of this file handles the instance, in either order. -/
theorem select0 :
    select g0 lt0 t0 ([false], [false, false]) ([true], [false, true, false]) = ([true], [false, true, false]) ∧
    select g0 lt0 t0 ([true], [false, true, false]) ([false], [false, false]) = ([true], [false, true, false]) := by
  have h1 := lemma42 (g := g0) (lt := lt0) least0 tri0 t0 ([false], [false, false])
    ([true], [false, true, false]) (Or.inr desc0)
  have h2 := lemma42 (g := g0) (lt := lt0) least0 tri0 t0 ([true], [false, true, false])
    ([false], [false, false]) (Or.inl desc0)
  rw [desc0] at h1 h2
  exact ⟨(Option.some.inj h1).symm, (Option.some.inj h2).symm⟩

end NexpSelector.Gap

#print axioms NexpSelector.Gap.gap
#print axioms NexpSelector.Gap.select0

namespace Rev3
open NexpPostorder NexpFrontier NexpHistory NexpSelector NexpSelector.Gap

/-- height 3 = 2n+1 with n = 1: the paper's shape for C : {0,1}^1 → {0,1}^2. -/
def t3 : Leaves Bool :=
  .fork (.fork (.fork (.leaf false) (.leaf false)) (.fork (.leaf false) (.leaf false)))
        (.fork (.fork (.leaf true) (.leaf false)) (.fork (.leaf false) (.leaf false)))

theorem desc3 : desc inv0 t3 = some ([true, false], [false, true, false]) := by
  simp [desc, reverse, t3, inv0]

theorem gap3 :
    Parses t3 [false, false] [false, false] ∧
    before [false, false] [true, false] ∧
    evalD g0 [false, false] [false, false] [false, false] = none ∧
    evalD g0 [true, false] [false, true, false] [false, false] = some false ∧
    evalD g0 [false, false] [false, false] [false, false, false] = evalD g0 [true, false] [false, true, false] [false, false, false] ∧
    evalD g0 [false, false] [false, false] [false, false, true] = evalD g0 [true, false] [false, true, false] [false, false, true] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Parses, roots, isFork, sub, t3]
  · simp [before]
  · simp [evalD]
  · simp [evalD, follow, g0]
  · simp [evalD, follow, g0]
  · simp [evalD, follow, g0]
end Rev3
#print axioms Rev3.gap3
#print axioms Rev3.desc3

-- End of chlr-lemma42/Gap3.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_8a810fa9
