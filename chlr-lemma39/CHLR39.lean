import Init

/-
  chlr-lemma39/CHLR39.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_dbc968f3.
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
-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma39/CHLR39.lean · wm__gh_jkivilin_dbc968f3_1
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

private theorem wm__gh_jkivilin_dbc968f3_1 : True := trivial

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

-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma39/CHLR39.lean · wm__gh_jkivilin_dbc968f3_2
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
-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma39/CHLR39.lean · wm__gh_jkivilin_dbc968f3_3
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

private theorem wm__gh_jkivilin_dbc968f3_3 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma39/CHLR39.lean · wm__gh_jkivilin_dbc968f3_4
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

-- End of chlr-lemma39/CHLR39.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_dbc968f3
