import Mathlib
import PEqualNP.Defs.CircuitLowerBounds

/-
  prefix-circuits/Adder.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f4386c79.
-/

/-!
# A linear-size, logarithmic-depth adder on the project's circuits

`adder`: for every `n` one list of at most `15 n + 1` AND, OR and NOT gates of fan-in at most 2
on `2n` inputs, with an output wire for each of the `n + 1` bits of the sum of the two `n`-bit
numbers, each of depth at most `4 ⌊log₂ n⌋ + 6`. The carries come from the prefix program of
lean/Prefix.lean over the (generate, propagate) semigroup.
-/

namespace SP67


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
-- github.com/jkivilin/pequalnp-related-findings · prefix-circuits/Adder.lean · wm__gh_jkivilin_f4386c79_1
      = outVf f (ins.map (val f d w G)) (ps.map (val f d w G)) := by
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

private theorem wm__gh_jkivilin_f4386c79_1 : True := trivial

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
-- github.com/jkivilin/pequalnp-related-findings · prefix-circuits/Adder.lean · wm__gh_jkivilin_f4386c79_2
      outs.map (fun o => (grun (fun a b => a * b) d G x).getD o d) = px x := by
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

private theorem wm__gh_jkivilin_f4386c79_2 : True := trivial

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


/-! ## Circuits without wire numbers, with depth -/

open PEqualNP.CircuitLowerBounds

/-- One gate more: its value on the wires so far. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- One gate more: its depth. -/
def dstep (d : List ℕ) (g : Gate) : List ℕ :=
  d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]

theorem gd_out {α : Type} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem depths_eq (C : Circuit) (n : ℕ) :
    C.depths n = C.gates.foldl dstep (List.replicate n 0) := rfl

theorem run_length (G : List Gate) : ∀ w : List Bool, (G.foldl step w).length = w.length + G.length := by
  induction G with
  | nil => intro w; simp
  | cons g G ih =>
    intro w
    rw [List.foldl_cons, ih]
    simp [step]
    omega

theorem run_prefix (G : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (G.foldl step w).getD i false = w.getD i false := by
  induction G with
  | nil => intro w i _; rfl
  | cons g G ih =>
    intro w i hi
    rw [List.foldl_cons, ih (step w g) i (by simp [step]; omega)]
    exact gd_left w _ i false hi

theorem drun_length (G : List Gate) : ∀ d : List ℕ, (G.foldl dstep d).length = d.length + G.length := by
  induction G with
  | nil => intro d; simp
  | cons g G ih =>
    intro d
    rw [List.foldl_cons, ih]
    simp [dstep]
    omega

theorem drun_prefix (G : List Gate) : ∀ (d : List ℕ) (i : ℕ), i < d.length →
    (G.foldl dstep d).getD i 0 = d.getD i 0 := by
  induction G with
  | nil => intro d i _; rfl
  | cons g G ih =>
    intro d i hi
    rw [List.foldl_cons, ih (dstep d g) i (by simp [dstep]; omega)]
    exact gd_left d _ i 0 hi

/-- The value of gate `j`: its operation on the wires before it; a wire that does not exist
yet reads `false`. -/
theorem run_gate (G : List Gate) : ∀ (w : List Bool) (j : ℕ) (hj : j < G.length),
    (G.foldl step w).getD (w.length + j) false
      = G[j].op.eval (G[j].inputs.map fun i =>
          if i < w.length + j then (G.foldl step w).getD i false else false) := by
  induction G with
  | nil => intro w j hj; simp at hj
  | cons g G ih =>
    intro w j hj
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : (G.foldl step (step w g)).getD (w.length + 0) false
          = (step w g).getD (w.length) false := by
        rw [Nat.add_zero]
        exact run_prefix G (step w g) w.length (by simp [step])
      rw [h1]
      have h2 : (step w g).getD w.length false
          = g.op.eval (g.inputs.map fun i => w.getD i false) := gd_last w _ false
      rw [h2]
      simp only [List.getElem_cons_zero, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ifp hi, run_prefix G (step w g) i (by simp [step]; omega)]
        exact (gd_left w _ i false hi).symm
      · rw [ifn hi]
        exact gd_out w i false (Nat.le_of_not_lt hi)
    | succ j =>
      have hj' : j < G.length := by simpa using hj
      have := ih (step w g) j hj'
      have e : (step w g).length + j = w.length + (j + 1) := by simp [step]; omega
      rw [e] at this
      rw [this]
      simp only [List.getElem_cons_succ]

/-- AND, OR and NOT gates of fan-in at most 2. -/
def Basis (G : List Gate) : Prop :=
  ∀ g ∈ G, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

abbrev Fn (n : ℕ) := (Fin n → Bool) → Bool

/-- One list of at most `s` gates on `n` inputs has, for every pair `(f, d)` in `S`, a wire that
carries `f` and has depth at most `d`. -/
def AvD (n s : ℕ) (S : Set (Fn n × ℕ)) : Prop :=
  ∃ gs : List Gate, gs.length ≤ s ∧ Basis gs ∧ ∀ p ∈ S, ∃ i, i < n + gs.length ∧
    (∀ x : Fin n → Bool, (gs.foldl step (List.ofFn x)).getD i false = p.1 x) ∧
    (gs.foldl dstep (List.replicate n 0)).getD i 0 ≤ p.2

theorem AvD.weaken {n s s' : ℕ} {S S' : Set (Fn n × ℕ)} (h : AvD n s S) (hs : s ≤ s')
    (hS : S' ⊆ S) : AvD n s' S' := by
  obtain ⟨gs, h1, h2, h3⟩ := h
  exact ⟨gs, h1.trans hs, h2, fun p hp => h3 p (hS hp)⟩

theorem AvD.inputs (n : ℕ) : AvD n 0 {p | ∃ i : Fin n, p = (fun x => x i, 0)} := by
  refine ⟨[], le_rfl, fun g hg => by simp at hg, ?_⟩
  rintro p ⟨i, rfl⟩
  refine ⟨i.val, by simp, fun x => ?_, ?_⟩
  · simp [List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD]

/-- One more gate reading the wires of the functions in `l` (at most two). -/
theorem AvD.gate {n s : ℕ} {S : Set (Fn n × ℕ)} (h : AvD n s S) (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (l : List (Fn n × ℕ))
    (hl : l.length ≤ 2) (hlS : ∀ p ∈ l, p ∈ S) (D : ℕ) (hD : ∀ p ∈ l, p.2 ≤ D) :
    AvD n (s + 1) (insert (fun x => op.eval (l.map fun p => p.1 x), D + 1) S) := by
  classical
  obtain ⟨gs, h1, h2, h3⟩ := h
  choose! wire w1 w2 w3 using h3
  refine ⟨gs ++ [⟨op, l.map wire⟩], by simp; omega, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact h2 g h
    · rw [List.mem_singleton.mp h]
      exact ⟨hop, by simpa using hl⟩
  · rintro p (rfl | hp)
    · refine ⟨n + gs.length, by simp, fun x => ?_, ?_⟩
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlen : (gs.foldl step (List.ofFn x)).length = n + gs.length := by
          rw [run_length]; simp
        rw [← hlen]
        show (_ ++ [_]).getD _ false = _
        rw [gd_last, List.map_map]
        congr 1
        apply List.map_congr_left
        intro q hq
        exact w2 q (hlS q hq) x
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlen : (gs.foldl dstep (List.replicate n 0)).length = n + gs.length := by
          rw [drun_length]; simp
        rw [← hlen]
        show (_ ++ [_]).getD _ 0 ≤ _
        rw [gd_last, List.map_map]
        have : ∀ (l' : List (Fn n × ℕ)), (∀ q ∈ l', q ∈ l) →
            (l'.map ((fun i => (gs.foldl dstep (List.replicate n 0)).getD i 0) ∘ wire)).foldr
              max 0 ≤ D := by
          intro l'
          induction l' with
          | nil => intro _; simp
          | cons q l' ih =>
            intro hq
            have hq1 := hq q (by simp)
            have := w3 q (hlS q hq1)
            have := hD q hq1
            have := ih (fun q' hq' => hq q' (by simp [hq']))
-- github.com/jkivilin/pequalnp-related-findings · prefix-circuits/Adder.lean · wm__gh_jkivilin_f4386c79_3
            simp only [List.map_cons, List.foldr_cons, Function.comp]
            omega
        have := this l (fun q hq => hq)
        omega
    · have hw := w1 p hp
      refine ⟨wire p, by simp; omega, fun x => ?_, ?_⟩
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        show (_ ++ [_]).getD _ false = _
        rw [gd_left _ _ _ _ (by rw [run_length]; simpa using hw)]
        exact w2 p hp x
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        show (_ ++ [_]).getD _ 0 ≤ _
        rw [gd_left _ _ _ _ (by rw [drun_length]; simpa using hw)]
        exact w3 p hp

private theorem wm__gh_jkivilin_f4386c79_3 : True := trivial

theorem AvD.and2 {n s : ℕ} {S : Set (Fn n × ℕ)} (h : AvD n s S) (f g : Fn n) (df dg D : ℕ)
    (hf : (f, df) ∈ S) (hg : (g, dg) ∈ S) (h1 : df ≤ D) (h2 : dg ≤ D) :
    AvD n (s + 1) (insert (fun x => f x && g x, D + 1) S) := by
  have := h.gate GateOp.and (by simp) [(f, df), (g, dg)] (by simp)
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption) D
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption)
  simpa [GateOp.eval] using this

theorem AvD.or2 {n s : ℕ} {S : Set (Fn n × ℕ)} (h : AvD n s S) (f g : Fn n) (df dg D : ℕ)
    (hf : (f, df) ∈ S) (hg : (g, dg) ∈ S) (h1 : df ≤ D) (h2 : dg ≤ D) :
    AvD n (s + 1) (insert (fun x => f x || g x, D + 1) S) := by
  have := h.gate GateOp.or (by simp) [(f, df), (g, dg)] (by simp)
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption) D
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption)
  simpa [GateOp.eval] using this

theorem AvD.not1 {n s : ℕ} {S : Set (Fn n × ℕ)} (h : AvD n s S) (f : Fn n) (df D : ℕ)
    (hf : (f, df) ∈ S) (h1 : df ≤ D) :
    AvD n (s + 1) (insert (fun x => !f x, D + 1) S) := by
  have := h.gate GateOp.not (by simp) [(f, df)] (by simp)
    (by intro p hp; simp at hp; rw [hp]; exact hf) D
    (by intro p hp; simp at hp; rw [hp]; exact h1)
  simpa [GateOp.eval] using this

theorem AvD.false0 {n s : ℕ} {S : Set (Fn n × ℕ)} (h : AvD n s S) :
    AvD n (s + 1) (insert (fun _ => false, 1) S) := by
  have := h.gate GateOp.or (by simp) [] (by simp) (by simp) 0 (by simp)
  simpa [GateOp.eval] using this

/-- Exclusive or: four gates, three levels. -/
theorem AvD.xor2 {n s : ℕ} {S : Set (Fn n × ℕ)} (h : AvD n s S) (f g : Fn n) (df dg D : ℕ)
    (hf : (f, df) ∈ S) (hg : (g, dg) ∈ S) (h1 : df ≤ D) (h2 : dg ≤ D) :
    AvD n (s + 4) (insert (fun x => xor (f x) (g x), D + 3) S) := by
  have a1 := h.or2 f g df dg D hf hg h1 h2
  have a2 := a1.and2 f g df dg D (Set.mem_insert_of_mem _ hf) (Set.mem_insert_of_mem _ hg) h1 h2
  have a3 := a2.not1 (fun x => f x && g x) (D + 1) (D + 1) (Set.mem_insert _ _) le_rfl
  have a4 := a3.and2 (fun x => f x || g x) (fun x => !(f x && g x)) (D + 1) (D + 1 + 1) (D + 2)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (Set.mem_insert _ _)
    (by omega) (by omega)
  refine a4.weaken (by omega) ?_
  rintro p (rfl | hp)
  · left
    refine Prod.ext ?_ rfl
    funext x
    show xor (f x) (g x) = ((f x || g x) && !(f x && g x))
    cases f x <;> cases g x <;> rfl
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ hp)))

/-- A step of fixed cost, repeated. -/
theorem AvD.iter {n : ℕ} (A : ℕ → Set (Fn n × ℕ)) (c : ℕ) (hstep : ∀ j s', AvD n s' (A j) →
    AvD n (s' + c) (A (j + 1))) : ∀ (m s : ℕ), AvD n s (A 0) → AvD n (s + c * m) (A m) := by
  intro m
  induction m with
  | zero => intro s h; simpa using h
  | succ m ih =>
    intro s h
    have := hstep m _ (ih s h)
    have e : s + c * m + c = s + c * (m + 1) := by ring
    rw [e] at this
    exact this

/-! ## Addition bit by bit -/

/-- The carry into position `i` of `X + Y`. -/
def crN (X Y : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => (X.testBit i && Y.testBit i) || (xor (X.testBit i) (Y.testBit i) && crN X Y i)

theorem carry_eq (X Y w : ℕ) : ∀ j, j ≤ w →
    BitVec.carry j (BitVec.ofNat w X) (BitVec.ofNat w Y) false = crN X Y j := by
  intro j
  induction j with
  | zero => intro _; simp [crN]
  | succ j ih =>
    intro hj
    rw [BitVec.carry_succ, ih (by omega), BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    have : j < w := by omega
    simp only [this, decide_true, Bool.true_and, crN]
    cases X.testBit j <;> cases Y.testBit j <;> cases crN X Y j <;> rfl

/-- Bit `i` of a sum: the two bits and the carry. -/
theorem testBit_add (X Y i : ℕ) :
    (X + Y).testBit i = xor (xor (X.testBit i) (Y.testBit i)) (crN X Y i) := by
  have h := BitVec.getLsbD_add (Nat.lt_succ_self i) (BitVec.ofNat (i + 1) X) (BitVec.ofNat (i + 1) Y)
  rw [carry_eq X Y (i + 1) i (by omega), BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat] at h
  simp only [Nat.lt_succ_self, decide_true, Bool.true_and] at h
  have e : (BitVec.ofNat (i + 1) X + BitVec.ofNat (i + 1) Y).getLsbD i = (X + Y).testBit i := by
    rw [← BitVec.ofNat_add, BitVec.getLsbD_ofNat]
    simp
  rw [e] at h
  rw [h]
  cases X.testBit i <;> cases Y.testBit i <;> cases crN X Y i <;> rfl

theorem ripple_getD : ∀ (l : List Carry) (c : Bool) (i : ℕ), i < l.length →
    (ripple c l).getD i false
      = ((l.getD i ⟨false, false⟩).g ||
          ((l.getD i ⟨false, false⟩).p && (c :: ripple c l).getD i false))
  | [], _, i, h => by simp at h
  | a :: l, c, 0, _ => by simp [ripple]
  | a :: l, c, i + 1, h => by
    have := ripple_getD l (a.g || (a.p && c)) i (by simpa using h)
    simp only [ripple, List.getD_cons_succ]
    rw [this]

theorem AvD.relax {n s : ℕ} {S : Set (Fn n × ℕ)} (h : AvD n s S) (f : Fn n) (d d' : ℕ)
    (hf : (f, d) ∈ S) (hd : d ≤ d') : AvD n s (insert (f, d') S) := by
  obtain ⟨gs, h1, h2, h3⟩ := h
  refine ⟨gs, h1, h2, ?_⟩
  rintro p (rfl | hp)
  · obtain ⟨i, hi, hv, hdp⟩ := h3 (f, d) hf
    exact ⟨i, hi, hv, le_trans hdp hd⟩
  · exact h3 p hp

/-! ## The carries as a circuit -/

section adder

variable (n : ℕ)

/-- Bit `j` of the first number. -/
def aB (x : Fin (n + n) → Bool) (j : Fin n) : Bool := x (Fin.castAdd n j)

/-- Bit `j` of the second number. -/
def bB (x : Fin (n + n) → Bool) (j : Fin n) : Bool := x (Fin.natAdd n j)

/-- Generate and propagate of every position. -/
def cin (x : Fin (n + n) → Bool) : List Carry :=
  List.ofFn (fun j : Fin n => (⟨aB n x j && bB n x j, xor (aB n x j) (bB n x j)⟩ : Carry))

def d0 : Carry := ⟨false, false⟩

/-- The semigroup wire `w` of the program `G` on the input `x`. -/
def V (G : List (ℕ × ℕ)) (x : Fin (n + n) → Bool) (w : ℕ) : Carry :=
  val (fun a b => a * b) d0 (cin n x) G w

/-- The depth of the semigroup wire `w`. -/
def dl (G : List (ℕ × ℕ)) (w : ℕ) : ℕ := val fD 0 (List.replicate n 0) G w

theorem cin_length (x : Fin (n + n) → Bool) : (cin n x).length = n := by
  simp [cin]

theorem V_out (G : List (ℕ × ℕ)) (x : Fin (n + n) → Bool) (w : ℕ) (hw : n + G.length ≤ w) :
    V n G x w = d0 := by
  unfold V val
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [grun_length, cin_length]; exact hw)]
  rfl

theorem dl_out (G : List (ℕ × ℕ)) (w : ℕ) (hw : n + G.length ≤ w) : dl n G w = 0 := by
  unfold dl val
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
    rw [grun_length, List.length_replicate]; exact hw)]
  rfl

theorem V_stable (G G' : List (ℕ × ℕ)) (x : Fin (n + n) → Bool) (w : ℕ)
    (hw : w < n + G.length) : V n (G ++ G') x w = V n G x w :=
  val_stable _ _ _ G G' w (by rw [cin_length]; exact hw)

theorem dl_stable (G G' : List (ℕ × ℕ)) (w : ℕ) (hw : w < n + G.length) :
    dl n (G ++ G') w = dl n G w :=
  val_stable _ _ _ G G' w (by rw [List.length_replicate]; exact hw)

theorem V_snoc (G : List (ℕ × ℕ)) (x : Fin (n + n) → Bool) (a b : ℕ) :
    V n (G ++ [(a, b)]) x (n + G.length) = V n G x a * V n G x b := by
  have := val_snoc (fun a b : Carry => a * b) d0 (cin n x) G a b
  rw [cin_length] at this
  exact this

theorem dl_snoc (G : List (ℕ × ℕ)) (a b : ℕ) :
    dl n (G ++ [(a, b)]) (n + G.length) = max (dl n G a) (dl n G b) + 1 := by
  have := val_snoc fD 0 (List.replicate n 0) G a b
  rw [List.length_replicate] at this
  exact this

theorem V_nil (x : Fin (n + n) → Bool) (w : ℕ) (hw : w < n) :
    V n [] x w = ⟨aB n x ⟨w, hw⟩ && bB n x ⟨w, hw⟩, xor (aB n x ⟨w, hw⟩) (bB n x ⟨w, hw⟩)⟩ := by
  unfold V val grun cin
  simp [List.getD_eq_getElem?_getD, hw]

theorem dl_nil (w : ℕ) : dl n [] w = 0 := by
  unfold dl val grun
  simp only [List.foldl_nil]
  rw [List.getD_eq_getElem?_getD]
  cases h : (List.replicate n 0)[w]? with
  | none => rfl
  | some v =>
    have := List.mem_of_getElem? h
    rw [List.mem_replicate] at this
    simp [this.2]

/-- What the Boolean circuit holds after the program `G`: the constant 0, and the two bits of
every semigroup wire, at depth at most twice the wire's depth plus 3. -/
def SA (G : List (ℕ × ℕ)) : Set (Fn (n + n) × ℕ) :=
  {q | q = (fun _ => false, 1) ∨ ∃ w, w < n + G.length ∧
    (q = (fun x => (V n G x w).g, 2 * dl n G w + 3) ∨
      q = (fun x => (V n G x w).p, 2 * dl n G w + 3))}

theorem have_g (G : List (ℕ × ℕ)) (a : ℕ) :
    ∃ D, D ≤ 2 * dl n G a + 3 ∧ ((fun x => (V n G x a).g, D) : Fn (n + n) × ℕ) ∈ SA n G := by
  by_cases h : a < n + G.length
  · exact ⟨_, le_rfl, Or.inr ⟨a, h, Or.inl rfl⟩⟩
  · refine ⟨1, by omega, Or.inl ?_⟩
    refine Prod.ext ?_ rfl
    funext x
    show (V n G x a).g = false
    rw [V_out n G x a (by omega)]
    rfl

theorem have_p (G : List (ℕ × ℕ)) (a : ℕ) :
    ∃ D, D ≤ 2 * dl n G a + 3 ∧ ((fun x => (V n G x a).p, D) : Fn (n + n) × ℕ) ∈ SA n G := by
  by_cases h : a < n + G.length
  · exact ⟨_, le_rfl, Or.inr ⟨a, h, Or.inr rfl⟩⟩
  · refine ⟨1, by omega, Or.inl ?_⟩
    refine Prod.ext ?_ rfl
    funext x
    show (V n G x a).p = false
    rw [V_out n G x a (by omega)]
    rfl

/-- One semigroup gate is three Boolean gates. -/
theorem stepP (G : List (ℕ × ℕ)) (a b s : ℕ) (h : AvD (n + n) s (SA n G)) :
    AvD (n + n) (s + 3) (SA n (G ++ [(a, b)])) := by
  obtain ⟨Dga, hga, mga⟩ := have_g n G a
  obtain ⟨Dpa, hpa, mpa⟩ := have_p n G a
  obtain ⟨Dgb, hgb, mgb⟩ := have_g n G b
  obtain ⟨Dpb, hpb, mpb⟩ := have_p n G b
  set M := 2 * max (dl n G a) (dl n G b) + 3 with hM
  have a1 := h.and2 (fun x => (V n G x b).p) (fun x => (V n G x a).g) Dpb Dga M mpb mga
    (by omega) (by omega)
  have a2 := a1.or2 (fun x => (V n G x b).g) (fun x => (V n G x b).p && (V n G x a).g) Dgb (M + 1)
    (M + 1) (Set.mem_insert_of_mem _ mgb) (Set.mem_insert _ _) (by omega) le_rfl
  have a3 := a2.and2 (fun x => (V n G x a).p) (fun x => (V n G x b).p) Dpa Dpb (M + 1)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ mpa))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ mpb)) (by omega) (by omega)
  refine a3.weaken le_rfl ?_
-- github.com/jkivilin/pequalnp-related-findings · prefix-circuits/Adder.lean · wm__gh_jkivilin_f4386c79_4
  rintro q (rfl | ⟨w, hw, hq⟩)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl rfl)))
  · rw [List.length_append, List.length_singleton] at hw
    by_cases hw' : w < n + G.length
    · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Or.inr ⟨w, hw', ?_⟩)))
      rcases hq with rfl | rfl
      · left
        rw [dl_stable n G _ w hw']
        refine Prod.ext ?_ rfl
        funext x
        show (V n (G ++ [(a, b)]) x w).g = (V n G x w).g
        rw [V_stable n G _ x w hw']
      · right
        rw [dl_stable n G _ w hw']
        refine Prod.ext ?_ rfl
        funext x
        show (V n (G ++ [(a, b)]) x w).p = (V n G x w).p
        rw [V_stable n G _ x w hw']
    · have e : w = n + G.length := by omega
      subst e
      have hd : 2 * dl n (G ++ [(a, b)]) (n + G.length) + 3 = M + 1 + 1 := by
        rw [dl_snoc]; omega
      rcases hq with rfl | rfl
      · rw [hd]
        have e : (fun x => (V n (G ++ [(a, b)]) x (n + G.length)).g)
            = (fun x => (V n G x b).g || ((V n G x b).p && (V n G x a).g)) := by
          funext x
          rw [V_snoc]
          rfl
        rw [e]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [hd]
        have e : (fun x => (V n (G ++ [(a, b)]) x (n + G.length)).p)
            = (fun x => (V n G x a).p && (V n G x b).p) := by
          funext x
          rw [V_snoc]
          rfl
        rw [e]
        exact Set.mem_insert _ _

/-- The first layer: generate and propagate of every position, and the constant 0. -/
theorem baseA : AvD (n + n) (1 + 5 * n) (SA n []) := by
  set A : ℕ → Set (Fn (n + n) × ℕ) := fun j =>
    {q | q = (fun _ => false, 1) ∨ (∃ i : Fin (n + n), q = (fun x => x i, 0)) ∨
      ∃ w, w < j ∧ w < n ∧ (q = (fun x => (V n [] x w).g, 2 * dl n [] w + 3) ∨
        q = (fun x => (V n [] x w).p, 2 * dl n [] w + 3))} with hA
  have h0 : AvD (n + n) 1 (A 0) := by
    refine (AvD.inputs (n + n)).false0.weaken le_rfl ?_
    rintro q (rfl | ⟨i, rfl⟩ | ⟨w, hw, _⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
    · omega
  have hstep : ∀ j s', AvD (n + n) s' (A j) → AvD (n + n) (s' + 5) (A (j + 1)) := by
    intro j s' h
    by_cases hj : j < n
    · have i1 : ((fun x => x (Fin.castAdd n ⟨j, hj⟩), 0) : Fn (n + n) × ℕ) ∈ A j :=
        Or.inr (Or.inl ⟨_, rfl⟩)
      have i2 : ((fun x => x (Fin.natAdd n ⟨j, hj⟩), 0) : Fn (n + n) × ℕ) ∈ A j :=
        Or.inr (Or.inl ⟨_, rfl⟩)
      have a1 := h.and2 _ _ 0 0 2 i1 i2 (by omega) (by omega)
      have a2 := a1.xor2 _ _ 0 0 0 (Set.mem_insert_of_mem _ i1) (Set.mem_insert_of_mem _ i2)
        le_rfl le_rfl
      refine a2.weaken (by omega) ?_
      rintro q (rfl | ⟨i, rfl⟩ | ⟨w, hw, hwn, hq⟩)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl rfl))
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr (Or.inl ⟨i, rfl⟩)))
      · by_cases hwj : w < j
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Or.inr (Or.inr ⟨w, hwj, hwn, hq⟩)))
        · have e : w = j := by omega
          subst e
          rcases hq with rfl | rfl
          · refine Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl ?_))
            refine Prod.ext ?_ (by simp [dl_nil])
            funext x
            show (V n [] x w).g = _
            rw [V_nil n x w hj]
            rfl
          · refine Set.mem_insert_iff.mpr (Or.inl ?_)
            refine Prod.ext ?_ (by simp [dl_nil])
            funext x
            show (V n [] x w).p = _
            rw [V_nil n x w hj]
            rfl
    · refine h.weaken (by omega) ?_
      rintro q (rfl | ⟨i, rfl⟩ | ⟨w, hw, hwn, hq⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨w, by omega, hwn, hq⟩)
  have := AvD.iter A 5 hstep n 1 h0
  refine this.weaken le_rfl ?_
  rintro q (rfl | ⟨w, hw, hq⟩)
  · exact Or.inl rfl
  · have hw' : w < n := by simpa using hw
    exact Or.inr (Or.inr ⟨w, hw', hw', hq⟩)

/-- The whole program: three Boolean gates for each semigroup gate. -/
theorem progA (G : List (ℕ × ℕ)) : AvD (n + n) (1 + 5 * n + 3 * G.length) (SA n G) := by
  induction G using List.reverseRecOn with
  | nil => simpa using baseA n
  | append_singleton G g ih =>
    obtain ⟨a, b⟩ := g
    refine (stepP n G a b _ ih).weaken (le_of_eq ?_) (fun q hq => hq)
    simp only [List.length_append, List.length_singleton]
    ring

/-- The two numbers. -/
def XN (x : Fin (n + n) → Bool) : ℕ := Nat.ofBits (aB n x)

private theorem wm__gh_jkivilin_f4386c79_4 : True := trivial

def YN (x : Fin (n + n) → Bool) : ℕ := Nat.ofBits (bB n x)

/-- Bit `i` of the sum. -/
def sumfn (i : ℕ) : Fn (n + n) := fun x => (XN n x + YN n x).testBit i

theorem map_getD {α β : Type} (l : List α) (f : α → β) (i : ℕ) (h : i < l.length) (d : β)
    (d' : α) : (l.map f).getD i d = f (l.getD i d') := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem cr_ripple (x : Fin (n + n) → Bool) : ∀ i, i ≤ n →
    crN (XN n x) (YN n x) i = (false :: ripple false (cin n x)).getD i false := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hin : i < n := by omega
    have hr := ripple_getD (cin n x) false i (by rw [cin_length]; exact hin)
    have hv : (cin n x).getD i ⟨false, false⟩
        = ⟨aB n x ⟨i, hin⟩ && bB n x ⟨i, hin⟩, xor (aB n x ⟨i, hin⟩) (bB n x ⟨i, hin⟩)⟩ :=
      V_nil n x i hin
    rw [hv] at hr
    simp only [crN, List.getD_cons_succ]
    rw [hr, ← ih (by omega)]
    unfold XN YN
    rw [Nat.testBit_ofBits_lt _ _ hin, Nat.testBit_ofBits_lt _ _ hin]

/-- The carry out of position `i` is the generate bit of the `i`-th output of the prefix
program. -/
theorem carry_wire (G : List (ℕ × ℕ)) (outs : List ℕ) (hlen : outs.length = n)
    (hval : ∀ (d : Carry) (l : List Carry), l.length = n →
      outs.map (fun o => (grun (fun a b => a * b) d G l).getD o d) = px l)
    (x : Fin (n + n) → Bool) (i : ℕ) (hi : i < n) :
    crN (XN n x) (YN n x) (i + 1) = (V n G x (outs.getD i 0)).g := by
  rw [cr_ripple n x (i + 1) (by omega), List.getD_cons_succ]
  have h1 := carry_prefix (cin n x)
  have hpl : (px (cin n x)).length = n := by rw [px_length, cin_length]
  have h2 := congrArg (fun L => L.getD i false) h1
  rw [map_getD _ _ i (by rw [hpl]; exact hi) false d0] at h2
  rw [← h2]
  have h3 := congrArg (fun L => L.getD i d0) (hval d0 (cin n x) (cin_length n x))
  rw [map_getD _ _ i (by rw [hlen]; exact hi) d0 0] at h3
  rw [← h3]
  rfl

theorem sum_low (G : List (ℕ × ℕ)) (x : Fin (n + n) → Bool) (i : ℕ) (hi : i < n) :
    sumfn n i x = xor (V n G x i).p (crN (XN n x) (YN n x) i) := by
  unfold sumfn
  rw [testBit_add]
  have e : V n G x i = V n [] x i := by
    have := V_stable n [] G x i (by simpa using hi)
    rwa [List.nil_append] at this
  rw [e, V_nil n x i hi]
  unfold XN YN
  rw [Nat.testBit_ofBits_lt _ _ hi, Nat.testBit_ofBits_lt _ _ hi]

theorem sum_top (x : Fin (n + n) → Bool) : sumfn n n x = crN (XN n x) (YN n x) n := by
  unfold sumfn
  rw [testBit_add]
  have h1 : (XN n x).testBit n = false :=
    Nat.testBit_lt_two_pow (Nat.ofBits_lt_two_pow _)
  have h2 : (YN n x).testBit n = false :=
    Nat.testBit_lt_two_pow (Nat.ofBits_lt_two_pow _)
  rw [h1, h2]
  cases crN (XN n x) (YN n x) n <;> rfl

theorem getD_mem (l : List ℕ) (i : ℕ) (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- All sum bits. -/
theorem sumA : AvD (n + n) (15 * n + 1)
    {q | ∃ i, i ≤ n ∧ q = (sumfn n i, 4 * Nat.log 2 n + 6)} := by
  obtain ⟨G, outs, hsize, hlen, hlt, hdep, hval⟩ := prefix_program.{0} n
  have hval' : ∀ (d : Carry) (l : List Carry), l.length = n →
      outs.map (fun o => (grun (fun a b => a * b) d G l).getD o d) = px l :=
    fun d l hl => hval Carry d l hl
  set B := 4 * Nat.log 2 n + 6 with hB
  set A : ℕ → Set (Fn (n + n) × ℕ) := fun j =>
    {q | q ∈ SA n G ∨ ∃ i, i < j ∧ i < n ∧ q = (sumfn n i, B)} with hA
  have h0 : AvD (n + n) (1 + 5 * n + 3 * G.length) (A 0) := by
    refine (progA n G).weaken le_rfl ?_
    rintro q (hq | ⟨i, hi, _⟩)
    · exact hq
    · omega
  have dl0 : ∀ j, j < n → dl n G j = 0 := by
    intro j hj
    have := dl_stable n [] G j (by simpa using hj)
    rw [List.nil_append] at this
    rw [this, dl_nil]
  have outw : ∀ k, k < n → outs.getD k 0 < n + G.length ∧ dl n G (outs.getD k 0) ≤ 2 * Nat.log 2 n := by
    intro k hk
    have hm := getD_mem outs k (by rw [hlen]; exact hk)
    exact ⟨hlt _ hm, hdep _ hm⟩
  have hstep : ∀ j s', AvD (n + n) s' (A j) → AvD (n + n) (s' + 4) (A (j + 1)) := by
    intro j s' h
    by_cases hj : j < n
    · have pm : ((fun x => (V n G x j).p, 2 * dl n G j + 3) : Fn (n + n) × ℕ) ∈ A j :=
        Or.inl (Or.inr ⟨j, by omega, Or.inr rfl⟩)
      have key : ∃ (cf : Fn (n + n)) (dc : ℕ), (cf, dc) ∈ A j ∧ dc ≤ 4 * Nat.log 2 n + 3 ∧
          ∀ x, cf x = crN (XN n x) (YN n x) j := by
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · exact ⟨fun _ => false, 1, Or.inl (Or.inl rfl), by omega, fun x => by rw [h0]; rfl⟩
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          obtain ⟨ho, hd⟩ := outw k (by omega)
          exact ⟨fun x => (V n G x (outs.getD k 0)).g, _,
            Or.inl (Or.inr ⟨_, ho, Or.inl rfl⟩), by omega,
            fun x => (carry_wire n G outs hlen hval' x k (by omega)).symm⟩
      obtain ⟨cf, dc, cm, cd, ce⟩ := key
      have a1 := h.xor2 _ cf _ dc (4 * Nat.log 2 n + 3) pm cm (by rw [dl0 j hj]; omega) cd
      refine a1.weaken le_rfl ?_
      rintro q (hq | ⟨i, hi, hin, rfl⟩)
      · exact Set.mem_insert_of_mem _ (Or.inl hq)
      · by_cases hij : i < j
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨i, hij, hin, rfl⟩)
        · have e : i = j := by omega
          subst e
          refine Set.mem_insert_iff.mpr (Or.inl ?_)
          refine Prod.ext ?_ rfl
          funext x
          show sumfn n i x = xor (V n G x i).p (cf x)
          rw [ce x]
          exact sum_low n G x i hin
    · refine h.weaken (by omega) ?_
      rintro q (hq | ⟨i, hi, hin, rfl⟩)
      · exact Or.inl hq
      · exact Or.inr ⟨i, by omega, hin, rfl⟩
  have hn := AvD.iter A 4 hstep n _ h0
  have key : ∃ (cf : Fn (n + n)) (dc : ℕ), (cf, dc) ∈ A n ∧ dc ≤ B ∧
      ∀ x, cf x = sumfn n n x := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · refine ⟨fun _ => false, 1, Or.inl (Or.inl rfl), by omega, fun x => ?_⟩
      rw [sum_top]
      have : ∀ m, m = 0 → crN (XN n x) (YN n x) m = false := by
        intro m hm
        rw [hm]
        rfl
      exact (this n h0).symm
    · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      obtain ⟨ho, hd⟩ := outw k (by omega)
-- github.com/jkivilin/pequalnp-related-findings · prefix-circuits/Adder.lean · wm__gh_jkivilin_f4386c79_5
      refine ⟨fun x => (V n G x (outs.getD k 0)).g, _,
        Or.inl (Or.inr ⟨_, ho, Or.inl rfl⟩), by omega, fun x => ?_⟩
      rw [sum_top]
      have := carry_wire n G outs hlen hval' x k (by omega)
      show (V n G x (outs.getD k 0)).g = _
      rw [← this]
      congr 1
      omega
  obtain ⟨cf, dc, cm, cd, ce⟩ := key
  have fin := hn.relax cf dc B cm cd
  refine fin.weaken (by omega) ?_
  rintro q ⟨i, hi, rfl⟩
  by_cases hin : i < n
  · exact Set.mem_insert_of_mem _ (Or.inr ⟨i, hin, hin, rfl⟩)
  · have e : i = n := by omega
    subst e
    refine Set.mem_insert_iff.mpr (Or.inl ?_)
    refine Prod.ext ?_ rfl
    funext x
    exact (ce x).symm

/-- Addition of two `n`-bit numbers: one list of at most `15 n + 1` AND, OR and NOT gates of
fan-in at most 2 on `2n` inputs (the first number, then the second, lowest bit first), and for
each `i ≤ n` an output wire that carries bit `i` of the sum and has depth at most
`4 ⌊log₂ n⌋ + 6`. -/
theorem adder : ∃ gs : List Gate, gs.length ≤ 15 * n + 1 ∧
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
    ∀ i, i ≤ n → ∃ o : ℕ,
      (∀ x : Fin (n + n) → Bool, (Circuit.mk gs o).eval (List.ofFn x)
        = (Nat.ofBits (fun j : Fin n => x (Fin.castAdd n j))
            + Nat.ofBits (fun j : Fin n => x (Fin.natAdd n j))).testBit i) ∧
      (Circuit.mk gs o).depth (n + n) ≤ 4 * Nat.log 2 n + 6 := by
  obtain ⟨gs, h1, h2, h3⟩ := sumA n
  refine ⟨gs, h1, h2, fun i hi => ?_⟩
  obtain ⟨o, _, hv, hd⟩ := h3 (sumfn n i, 4 * Nat.log 2 n + 6) ⟨i, hi, rfl⟩
  exact ⟨o, fun x => hv x, hd⟩

end adder

end SP67

#print axioms SP67.adder

#print axioms SP67.adder

-- End of prefix-circuits/Adder.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f4386c79
