
/-
  chlr-lemma42/Selector.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_17fee55a.
-/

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
    | nil => exact Or.inl (before_cons_nil _ _)
    | cons b q =>
      by_cases hab : a = b
      · subst hab
        have : p ≠ q := fun e => h (by rw [e])
        rcases ih q this with h1 | h1
        · exact Or.inl (by simpa [before] using h1)
        · exact Or.inr (by simpa [before] using h1)
      · cases a <;> cases b <;> simp_all [before]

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
-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma42/Selector.lean · wm__gh_jkivilin_17fee55a_1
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
-- github.com/jkivilin/pequalnp-related-findings · chlr-lemma42/Selector.lean · wm__gh_jkivilin_17fee55a_2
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

-- End of chlr-lemma42/Selector.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_17fee55a
