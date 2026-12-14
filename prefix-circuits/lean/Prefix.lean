import Mathlib

/-
  prefix-circuits/lean/Prefix.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_d02e3503.
-/

/-!
# Prefix circuits of linear size and logarithmic depth

A straight-line program over a semigroup is a list of gates `(i, j)`: each multiplies two
earlier wires and makes a new wire. `prefix_program`: for every `n` there is a program with at
most `2n` gates and depth at most `2 ⌊log₂ n⌋` that computes all prefixes `x₀ ⋯ xᵢ` of its `n`
inputs, over every semigroup (the pairing recursion of Brent and Kung, a form of Ladner and
Fischer's).
-/

namespace SP60

universe u

theorem ifp {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifn {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

theorem gd_left {α : Type u} (l l' : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gd_last {α : Type u} (l : List α) (a d : α) : (l ++ [a]).getD l.length d = a := by
  simp

/-! ## Programs -/

variable {α : Type u}

/-- One gate more: the operation `f` on two wires (`d` if a wire does not exist). -/
def gstep (f : α → α → α) (d : α) (w : List α) (g : ℕ × ℕ) : List α :=
  w ++ [f (w.getD g.1 d) (w.getD g.2 d)]

/-- All wires after running the gates `G` on the wires `w`. -/
def grun (f : α → α → α) (d : α) (G : List (ℕ × ℕ)) (w : List α) : List α :=
  G.foldl (gstep f d) w

/-- The wire `i` after running `G`. -/
def val (f : α → α → α) (d : α) (w : List α) (G : List (ℕ × ℕ)) (i : ℕ) : α :=
  (grun f d G w).getD i d

theorem grun_length (f : α → α → α) (d : α) (G : List (ℕ × ℕ)) :
    ∀ w : List α, (grun f d G w).length = w.length + G.length := by
  induction G with
  | nil => intro w; simp [grun]
  | cons g G ih =>
    intro w
    have := ih (gstep f d w g)
    simp only [grun, List.foldl_cons] at this ⊢
    rw [this]
    simp [gstep]
    omega

theorem grun_prefix (f : α → α → α) (d : α) (G : List (ℕ × ℕ)) : ∀ (w : List α) (i : ℕ),
    i < w.length → (grun f d G w).getD i d = w.getD i d := by
  induction G with
  | nil => intro w i _; rfl
  | cons g G ih =>
    intro w i hi
    have := ih (gstep f d w g) i (by simp [gstep]; omega)
    simp only [grun, List.foldl_cons] at this ⊢
    rw [this]
    exact gd_left w _ i d hi

theorem grun_append (f : α → α → α) (d : α) (G G' : List (ℕ × ℕ)) (w : List α) :
    grun f d (G ++ G') w = grun f d G' (grun f d G w) := by
  simp [grun, List.foldl_append]

/-- Later gates do not change a wire. -/
theorem val_stable (f : α → α → α) (d : α) (w : List α) (G G' : List (ℕ × ℕ)) (i : ℕ)
    (hi : i < w.length + G.length) : val f d w (G ++ G') i = val f d w G i := by
  unfold val
  rw [grun_append]
  exact grun_prefix f d G' _ i (by rw [grun_length]; exact hi)

theorem val_snoc (f : α → α → α) (d : α) (w : List α) (G : List (ℕ × ℕ)) (a b : ℕ) :
    val f d w (G ++ [(a, b)]) (w.length + G.length) = f (val f d w G a) (val f d w G b) := by
  unfold val
  rw [grun_append]
  show (gstep f d (grun f d G w) (a, b)).getD _ d = _
  rw [← grun_length f d G w]
  exact gd_last _ _ d

/-! ## The value side of the recursion -/

/-- Products of neighbouring pairs. -/
def ppf (f : α → α → α) : List α → List α
  | a :: b :: l => f a b :: ppf f l
  | _ => []

theorem ppf_length (f : α → α → α) : ∀ l : List α, (ppf f l).length = l.length / 2
  | [] => by simp [ppf]
  | [_] => by simp [ppf]
  | _ :: _ :: l => by
    simp only [ppf, List.length_cons, ppf_length f l]
    omega

/-- From the prefixes `p` of the pairs: the prefixes at the remaining positions. -/
def fixVf (f : α → α → α) : α → List α → List α → List α
  | prev, a :: _ :: rest, p :: ps => f prev a :: p :: fixVf f p rest ps
  | prev, [a], _ => [f prev a]
  | _, _, _ => []

def outVf (f : α → α → α) : List α → List α → List α
  | a0 :: _ :: rest, p0 :: ps => a0 :: p0 :: fixVf f p0 rest ps
  | l, _ => l

/-- The recursion, on values. -/
def pxalg (f : α → α → α) : ℕ → List α → List α
  | 0, l => l
  | k + 1, l => if l.length ≤ 1 then l else outVf f l (pxalg f k (ppf f l))

/-! ## The program -/

/-- Multiply neighbouring pairs; returns the gates so far and the new wires. -/
def pairs (n0 : ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) × List ℕ
  | a :: b :: rest, G =>
    ((pairs n0 rest (G ++ [(a, b)])).1, (n0 + G.length) :: (pairs n0 rest (G ++ [(a, b)])).2)
  | _, G => (G, [])

def fixP (n0 : ℕ) : ℕ → List ℕ → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) × List ℕ
  | prev, a :: _ :: rest, p :: ps, G =>
    ((fixP n0 p rest ps (G ++ [(prev, a)])).1,
      (n0 + G.length) :: p :: (fixP n0 p rest ps (G ++ [(prev, a)])).2)
  | prev, [a], _, G => (G ++ [(prev, a)], [n0 + G.length])
  | _, _, _, G => (G, [])

def outP (n0 : ℕ) : List ℕ → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) × List ℕ
  | a0 :: _ :: rest, p0 :: ps, G => ((fixP n0 p0 rest ps G).1, a0 :: p0 :: (fixP n0 p0 rest ps G).2)
  | l, _, G => (G, l)

/-- The prefix program for the wires `ins`, with fuel `k`. -/
def pfx (n0 : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) × List ℕ
  | 0, ins, G => (G, ins)
  | k + 1, ins, G =>
    if ins.length ≤ 1 then (G, ins)
    else outP n0 ins (pfx n0 k (pairs n0 ins G).2 (pairs n0 ins G).1).2
      (pfx n0 k (pairs n0 ins G).2 (pairs n0 ins G).1).1

theorem pairs_spec (f : α → α → α) (d : α) (w : List α) : ∀ (ins : List ℕ) (G : List (ℕ × ℕ)),
    (∀ a ∈ ins, a < w.length + G.length) →
    (∃ E, (pairs w.length ins G).1 = G ++ E ∧ E.length = ins.length / 2) ∧
    (∀ y ∈ (pairs w.length ins G).2, y < w.length + (pairs w.length ins G).1.length) ∧
    (pairs w.length ins G).2.map (val f d w (pairs w.length ins G).1)
      = ppf f (ins.map (val f d w G))
  | [], G, _ => by simp [pairs, ppf]
  | [_], G, _ => by simp [pairs, ppf]
  | a :: b :: rest, G, h => by
    have hrest : ∀ c ∈ rest, c < w.length + (G ++ [(a, b)]).length := fun c hc => by
      have := h c (by simp [hc])
      simp only [List.length_append, List.length_singleton]
      omega
    obtain ⟨⟨E, hE, hEl⟩, hy, hv⟩ := pairs_spec f d w rest (G ++ [(a, b)]) hrest
    simp only [pairs]
    refine ⟨⟨(a, b) :: E, by rw [hE]; simp, by simp only [List.length_cons, hEl]; omega⟩, ?_, ?_⟩
    · intro y hy'
      rcases List.mem_cons.mp hy' with h' | h'
      · rw [h', hE]
        simp only [List.length_append, List.length_singleton]
        omega
      · exact hy y h'
    · simp only [List.map_cons, ppf]
      congr 1
      · rw [hE, val_stable f d w _ E _ (by simp), val_snoc]
      · rw [hv]
        congr 1
        apply List.map_congr_left
        intro c hc
        exact val_stable f d w G _ c (h c (by simp [hc]))

theorem fixP_spec (f : α → α → α) (d : α) (w : List α) :
    ∀ (rest : List ℕ) (prev : ℕ) (ps : List ℕ) (G : List (ℕ × ℕ)),
    prev < w.length + G.length → (∀ a ∈ rest, a < w.length + G.length) →
    (∀ a ∈ ps, a < w.length + G.length) →
    (∃ E, (fixP w.length prev rest ps G).1 = G ++ E ∧ 2 * E.length ≤ rest.length + 1) ∧
    (∀ y ∈ (fixP w.length prev rest ps G).2, y < w.length + (fixP w.length prev rest ps G).1.length) ∧
    (fixP w.length prev rest ps G).2.map (val f d w (fixP w.length prev rest ps G).1)
      = fixVf f (val f d w G prev) (rest.map (val f d w G)) (ps.map (val f d w G))
  | [], prev, ps, G, _, _, _ => by
    refine ⟨⟨[], by simp [fixP], by simp⟩, by simp [fixP], by simp [fixP, fixVf]⟩
  | [a], prev, ps, G, hp, hr, _ => by
    refine ⟨⟨[(prev, a)], by simp [fixP], by simp⟩, ?_, ?_⟩
    · intro y hy
      simp only [fixP, List.mem_singleton] at hy
      rw [hy]
      simp [fixP]
    · simp only [fixP, List.map_cons, List.map_nil, fixVf]
      rw [val_snoc]
  | a :: b :: rest, prev, [], G, _, _, _ => by
    refine ⟨⟨[], by simp [fixP], by simp⟩, by simp [fixP], by simp [fixP, fixVf]⟩
  | a :: b :: rest, prev, p :: ps, G, hp, hr, hps => by
    have hp' : p < w.length + (G ++ [(prev, a)]).length := by
      have := hps p (by simp)
      simp only [List.length_append, List.length_singleton]
      omega
    have hr' : ∀ c ∈ rest, c < w.length + (G ++ [(prev, a)]).length := fun c hc => by
      have := hr c (by simp [hc])
      simp only [List.length_append, List.length_singleton]
      omega
    have hps' : ∀ c ∈ ps, c < w.length + (G ++ [(prev, a)]).length := fun c hc => by
      have := hps c (by simp [hc])
      simp only [List.length_append, List.length_singleton]
      omega
    obtain ⟨⟨E, hE, hEl⟩, hy, hv⟩ := fixP_spec f d w rest p ps (G ++ [(prev, a)]) hp' hr' hps'
    simp only [fixP]
    refine ⟨⟨(prev, a) :: E, by rw [hE]; simp, by simp only [List.length_cons]; omega⟩, ?_, ?_⟩
    · intro y hy'
      rcases List.mem_cons.mp hy' with h' | h'
      · rw [h', hE]
        simp only [List.length_append, List.length_singleton]
        omega
      · rcases List.mem_cons.mp h' with h'' | h''
        · rw [h'', hE]
          have := hps p (by simp)
          simp only [List.length_append, List.length_singleton]
          omega
        · exact hy y h''
    · simp only [List.map_cons, fixVf]
      have st : ∀ c, c < w.length + G.length →
          val f d w (G ++ [(prev, a)]) c = val f d w G c :=
        fun c hc => val_stable f d w G _ c hc
      congr 1
      · rw [hE, val_stable f d w _ E _ (by simp), val_snoc]
      · congr 1
        · rw [hE, val_stable f d w _ E _ (by
            have := hps p (by simp)
            simp only [List.length_append, List.length_singleton]
            omega)]
          exact st p (hps p (by simp))
        · rw [hv, st p (hps p (by simp))]
          congr 1
          · apply List.map_congr_left
            intro c hc
            exact st c (hr c (by simp [hc]))
          · apply List.map_congr_left
            intro c hc
            exact st c (hps c (by simp [hc]))

theorem outP_spec (f : α → α → α) (d : α) (w : List α) (ins ps : List ℕ) (G : List (ℕ × ℕ))
    (hi : ∀ a ∈ ins, a < w.length + G.length) (hps : ∀ a ∈ ps, a < w.length + G.length) :
    (∃ E, (outP w.length ins ps G).1 = G ++ E ∧ 2 * E.length + 1 ≤ ins.length ∨
      (outP w.length ins ps G).1 = G ++ E ∧ E = []) ∧
    (∀ y ∈ (outP w.length ins ps G).2, y < w.length + (outP w.length ins ps G).1.length) ∧
    (outP w.length ins ps G).2.map (val f d w (outP w.length ins ps G).1)
      = outVf f (ins.map (val f d w G)) (ps.map (val f d w G)) := by
-- github.com/jkivilin/pequalnp-related-findings · prefix-circuits/lean/Prefix.lean · wm__gh_jkivilin_d02e3503_1
  rcases ins with _ | ⟨a0, _ | ⟨a1, rest⟩⟩
  · refine ⟨⟨[], Or.inr ⟨by simp [outP], rfl⟩⟩, by simp [outP], by simp [outP, outVf]⟩
  · refine ⟨⟨[], Or.inr ⟨by simp [outP], rfl⟩⟩, ?_, by simp [outP, outVf]⟩
    intro y hy
    simp only [outP, List.mem_singleton] at hy
    rw [hy]
    exact hi a0 (by simp)
  · rcases ps with _ | ⟨p0, ps⟩
    · refine ⟨⟨[], Or.inr ⟨by simp [outP], rfl⟩⟩, ?_, by simp [outP, outVf]⟩
      intro y hy
      simp only [outP] at hy
      exact hi y hy
    · obtain ⟨⟨E, hE, hEl⟩, hy, hv⟩ := fixP_spec f d w rest p0 ps G (hps p0 (by simp))
        (fun c hc => hi c (by simp [hc])) (fun c hc => hps c (by simp [hc]))
      simp only [outP]
      refine ⟨⟨E, Or.inl ⟨hE, by simp only [List.length_cons]; omega⟩⟩, ?_, ?_⟩
      · intro y hy'
        rcases List.mem_cons.mp hy' with h' | h'
        · rw [h', hE]
          have := hi a0 (by simp)
          simp only [List.length_append]
          omega
        · rcases List.mem_cons.mp h' with h'' | h''
          · rw [h'', hE]
            have := hps p0 (by simp)
            simp only [List.length_append]
            omega
          · exact hy y h''
      · simp only [List.map_cons, outVf]
        congr 1
        · rw [hE]
          exact val_stable f d w G E a0 (hi a0 (by simp))
        · congr 1
          rw [hE]
          exact val_stable f d w G E p0 (hps p0 (by simp))

private theorem wm__gh_jkivilin_d02e3503_1 : True := trivial

theorem pfx_spec (f : α → α → α) (d : α) (w : List α) : ∀ (k : ℕ) (ins : List ℕ)
    (G : List (ℕ × ℕ)), (∀ a ∈ ins, a < w.length + G.length) →
    (∃ E, (pfx w.length k ins G).1 = G ++ E ∧ E.length ≤ 2 * ins.length) ∧
    (∀ y ∈ (pfx w.length k ins G).2, y < w.length + (pfx w.length k ins G).1.length) ∧
    (pfx w.length k ins G).2.map (val f d w (pfx w.length k ins G).1)
      = pxalg f k (ins.map (val f d w G)) := by
  intro k
  induction k with
  | zero =>
    intro ins G h
    exact ⟨⟨[], by simp [pfx], by simp⟩, by simpa [pfx] using h, by simp [pfx, pxalg]⟩
  | succ k ih =>
    intro ins G h
    simp only [pfx, pxalg, List.length_map]
    by_cases hl : ins.length ≤ 1
    · rw [ifp hl, ifp hl]
      exact ⟨⟨[], by simp, by simp⟩, h, rfl⟩
    · rw [ifn hl, ifn hl]
      obtain ⟨⟨E1, hE1, hE1l⟩, hy1, hv1⟩ := pairs_spec f d w ins G h
      obtain ⟨⟨E2, hE2, hE2l⟩, hy2, hv2⟩ := ih (pairs w.length ins G).2 (pairs w.length ins G).1 hy1
      have ylen : (pairs w.length ins G).2.length = ins.length / 2 := by
        have := congrArg List.length hv1
        rw [List.length_map, ppf_length, List.length_map] at this
        exact this
      have hi3 : ∀ a ∈ ins, a < w.length
          + (pfx w.length k (pairs w.length ins G).2 (pairs w.length ins G).1).1.length := by
        intro a ha
        have := h a ha
        rw [hE2, hE1]
        simp only [List.length_append]
        omega
      obtain ⟨⟨E3, hE3⟩, hy3, hv3⟩ := outP_spec f d w ins
        (pfx w.length k (pairs w.length ins G).2 (pairs w.length ins G).1).2
        (pfx w.length k (pairs w.length ins G).2 (pairs w.length ins G).1).1 hi3 hy2
      refine ⟨⟨E1 ++ E2 ++ E3, ?_, ?_⟩, hy3, ?_⟩
      · rcases hE3 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3, hE2, hE1] <;> simp
      · rcases hE3 with ⟨_, h3⟩ | ⟨_, h3⟩
        · simp only [List.length_append]
          rw [ylen] at hE2l
          omega
        · rw [h3]
          simp only [List.length_append, List.length_nil]
          rw [ylen] at hE2l
          omega
      · rw [hv3, hv2, hv1]
        congr 1
        apply List.map_congr_left
        intro a ha
        rw [hE2, hE1, List.append_assoc]
        exact val_stable f d w G _ a (h a ha)

/-! ## Semigroups: the recursion gives the prefixes -/

section semigroup

variable {S : Type u} [Semigroup S]

/-- The products `acc * b₁`, `acc * b₁ * b₂`, and so on. -/
def pa : S → List S → List S
  | _, [] => []
  | acc, b :: l => (acc * b) :: pa (acc * b) l

/-- The prefixes `x₀`, `x₀ x₁`, `x₀ x₁ x₂`, and so on. -/
def px : List S → List S
  | [] => []
  | a :: l => a :: pa a l

theorem pa_length : ∀ (l : List S) (acc : S), (pa acc l).length = l.length
  | [], _ => rfl
  | _ :: l, _ => by simp [pa, pa_length l]

theorem px_length (l : List S) : (px l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a l => simp [px, pa_length]

theorem fix_pa : ∀ (rest : List S) (acc : S),
    fixVf (fun a b => a * b) acc rest (pa acc (ppf (fun a b => a * b) rest)) = pa acc rest
  | [], acc => by simp [pa, fixVf]
  | [a], acc => by simp [pa, fixVf]
  | a :: b :: r, acc => by
    simp only [ppf, pa, fixVf]
    rw [fix_pa r (acc * (a * b)), mul_assoc]

theorem out_px (l : List S) (h : 2 ≤ l.length) :
    outVf (fun a b => a * b) l (px (ppf (fun a b => a * b) l)) = px l := by
  rcases l with _ | ⟨a0, _ | ⟨a1, rest⟩⟩
  · simp at h
  · simp at h
  · simp only [ppf, px, outVf, pa]
    rw [fix_pa]

theorem pxalg_px : ∀ (k : ℕ) (l : List S), l.length < 2 ^ k →
    pxalg (fun a b => a * b) k l = px l := by
  intro k
  induction k with
  | zero =>
    intro l h
    have : l = [] := List.length_eq_zero_iff.mp (by simpa using h)
    rw [this]
    rfl
  | succ k ih =>
    intro l h
    simp only [pxalg]
    by_cases hl : l.length ≤ 1
    · rw [ifp hl]
      rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
      · rfl
      · rfl
      · simp at hl
    · rw [ifn hl, ih (ppf _ l) (by rw [ppf_length]; rw [pow_succ] at h; omega)]
      exact out_px l (by omega)

end semigroup

/-! ## Depth -/

/-- The depth of a gate from the depths of its two wires. -/
def fD (a b : ℕ) : ℕ := max a b + 1

theorem ppf_bound : ∀ (l : List ℕ) (Δ : ℕ), (∀ a ∈ l, a ≤ Δ) → ∀ o ∈ ppf fD l, o ≤ Δ + 1
  | [], _, _ => by simp [ppf]
  | [_], _, _ => by simp [ppf]
  | a :: b :: l, Δ, h => by
    intro o ho
    simp only [ppf, List.mem_cons] at ho
    rcases ho with h1 | h1
    · have ha := h a (by simp)
      have hb := h b (by simp)
      rw [h1]
      unfold fD
      omega
    · exact ppf_bound l Δ (fun c hc => h c (by simp [hc])) o h1

theorem fix_bound : ∀ (rest : List ℕ) (prev : ℕ) (ps : List ℕ) (B : ℕ), prev ≤ B →
    (∀ a ∈ rest, a ≤ B) → (∀ a ∈ ps, a ≤ B) → ∀ o ∈ fixVf fD prev rest ps, o ≤ B + 1
  | [], _, _, _, _, _, _ => by simp [fixVf]
  | [a], prev, _, B, hp, hr, _ => by
    intro o ho
    simp only [fixVf, List.mem_singleton] at ho
    have := hr a (by simp)
    rw [ho]
    unfold fD
    omega
  | _ :: _ :: _, _, [], _, _, _, _ => by simp [fixVf]
  | a :: b :: rest, prev, p :: ps, B, hp, hr, hps => by
    intro o ho
    simp only [fixVf, List.mem_cons] at ho
    rcases ho with h1 | h1 | h1
    · have := hr a (by simp)
      rw [h1]
      unfold fD
      omega
    · have := hps p (by simp)
      omega
    · exact fix_bound rest p ps B (hps p (by simp)) (fun c hc => hr c (by simp [hc]))
        (fun c hc => hps c (by simp [hc])) o h1

theorem pxalg_bound : ∀ (k : ℕ) (l : List ℕ) (Δ : ℕ), (∀ a ∈ l, a ≤ Δ) →
    ∀ o ∈ pxalg fD k l, o ≤ Δ + 2 * Nat.log 2 l.length := by
  intro k
  induction k with
  | zero =>
    intro l Δ h o ho
    have := h o (by simpa [pxalg] using ho)
    omega
  | succ k ih =>
    intro l Δ h o ho
    simp only [pxalg] at ho
    by_cases hl : l.length ≤ 1
    · rw [ifp hl] at ho
      have := h o ho
      omega
    · rw [ifn hl] at ho
      have hlog : Nat.log 2 l.length = Nat.log 2 (l.length / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      have hps := ih (ppf fD l) (Δ + 1) (ppf_bound l Δ h)
      rw [ppf_length] at hps
      rcases l with _ | ⟨a0, _ | ⟨a1, rest⟩⟩
      · simp at hl
      · simp at hl
      · rcases hq : pxalg fD k (ppf fD (a0 :: a1 :: rest)) with _ | ⟨p0, ps⟩
        · rw [hq] at ho
          simp only [outVf] at ho
          have := h o ho
          omega
        · rw [hq] at ho hps
          simp only [outVf, List.mem_cons] at ho
          rcases ho with h1 | h1 | h1
          · have := h a0 (by simp)
            omega
          · have := hps p0 (by simp)
            omega
          · have := fix_bound rest p0 ps (Δ + 1 + 2 * Nat.log 2 ((a0 :: a1 :: rest).length / 2))
              (hps p0 (by simp)) (fun c hc => by have := h c (by simp [hc]); omega)
              (fun c hc => hps c (by simp [hc])) o h1
            omega

/-! ## The theorem -/

theorem range_map_getD (x : List α) (d : α) :
    (List.range x.length).map (fun i => x.getD i d) = x := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- All prefixes with at most `2n` gates and depth at most `2 ⌊log₂ n⌋`: one program for every
semigroup. The wires `0` to `n - 1` are the inputs; `outs` lists the wires of the prefixes. -/
theorem prefix_program (n : ℕ) : ∃ (G : List (ℕ × ℕ)) (outs : List ℕ),
    G.length ≤ 2 * n ∧ outs.length = n ∧ (∀ o ∈ outs, o < n + G.length) ∧
    (∀ o ∈ outs, (grun fD 0 G (List.replicate n 0)).getD o 0 ≤ 2 * Nat.log 2 n) ∧
    ∀ (S : Type u) [Semigroup S] (d : S) (x : List S), x.length = n →
      outs.map (fun o => (grun (fun a b => a * b) d G x).getD o d) = px x := by
-- github.com/jkivilin/pequalnp-related-findings · prefix-circuits/lean/Prefix.lean · wm__gh_jkivilin_d02e3503_2
  refine ⟨(pfx n n (List.range n) []).1, (pfx n n (List.range n) []).2, ?_⟩
  have hr : ∀ a ∈ List.range n, a < n + ([] : List (ℕ × ℕ)).length := by
    intro a ha
    simpa using ha
  have vals : ∀ (S : Type u) [Semigroup S] (d : S) (x : List S), x.length = n →
      (pfx n n (List.range n) []).2.map
        (fun o => (grun (fun a b => a * b) d (pfx n n (List.range n) []).1 x).getD o d) = px x := by
    intro S _ d x hx
    subst hx
    obtain ⟨_, _, hv⟩ := pfx_spec (fun a b : S => a * b) d x x.length (List.range x.length) [] hr
    have e : (List.range x.length).map (val (fun a b : S => a * b) d x []) = x :=
      range_map_getD x d
    rw [e, pxalg_px _ _ Nat.lt_two_pow_self] at hv
    exact hv
  have hD := pfx_spec fD 0 (List.replicate n 0) n (List.range n) []
    (by rw [List.length_replicate]; exact hr)
  rw [List.length_replicate] at hD
  obtain ⟨⟨E, hE, hEl⟩, hy, hv⟩ := hD
  refine ⟨?_, ?_, hy, ?_, vals⟩
  · rw [hE]
    simpa using hEl
  · have := congrArg List.length (vals (ULift.{u} ℕ) (ULift.up 1) (List.replicate n (ULift.up 1))
      (by simp))
    rw [List.length_map, px_length, List.length_replicate] at this
    exact this
  · intro o ho
    have hm : val fD 0 (List.replicate n 0) (pfx n n (List.range n) []).1 o
        ∈ pxalg fD n ((List.range n).map (val fD 0 (List.replicate n 0) [])) := by
      rw [← hv]
      exact List.mem_map_of_mem ho
    have hb := pxalg_bound n ((List.range n).map (val fD 0 (List.replicate n 0) [])) 0
      (fun a ha => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        show (List.replicate n 0).getD i 0 ≤ 0
        rw [List.getD_eq_getElem?_getD]
        cases h : (List.replicate n 0)[i]? with
        | none => simp
        | some v =>
          have := List.mem_of_getElem? h
          rw [List.mem_replicate] at this
          simp [this.2]) _ hm
    rw [List.length_map, List.length_range] at hb
    have hb' : val fD 0 (List.replicate n 0) (pfx n n (List.range n) []).1 o
        ≤ 2 * Nat.log 2 n := by simpa using hb
    exact hb'

/-! ## Carries are prefixes -/

/-- Generate and propagate of a block of positions. -/
structure Carry where
  g : Bool
  p : Bool

/-- A lower block followed by a higher block. -/
instance : Mul Carry := ⟨fun lo hi => ⟨hi.g || (hi.p && lo.g), lo.p && hi.p⟩⟩

private theorem wm__gh_jkivilin_d02e3503_2 : True := trivial

instance : Semigroup Carry where
  mul_assoc := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    show Carry.mk _ _ = Carry.mk _ _
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- The carries out of the positions, one after the other, from the carry `c` in. -/
def ripple : Bool → List Carry → List Bool
  | _, [] => []
  | c, a :: l => (a.g || (a.p && c)) :: ripple (a.g || (a.p && c)) l

theorem pa_ripple : ∀ (l : List Carry) (acc : Carry),
    (pa acc l).map Carry.g = ripple acc.g l
  | [], _ => rfl
  | a :: l, acc => by
    simp only [pa, List.map_cons, ripple]
    rw [pa_ripple l (acc * a)]
    rfl

/-- The carry out of every position is the generate bit of the prefix product: so the carries
of an addition come from the prefix program with three Boolean gates for each of its gates. -/
theorem carry_prefix (l : List Carry) : (px l).map Carry.g = ripple false l := by
  cases l with
  | nil => rfl
  | cons a l =>
    simp only [px, List.map_cons, ripple, Bool.and_false, Bool.or_false]
    rw [pa_ripple]

end SP60

#print axioms SP60.prefix_program
#print axioms SP60.carry_prefix

#print axioms SP60.prefix_program
#print axioms SP60.carry_prefix

-- End of prefix-circuits/lean/Prefix.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_d02e3503
