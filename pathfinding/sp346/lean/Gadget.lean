import Mathlib.Logic.Equiv.Fin.Basic
import PEqualNP.Defs.BinaryCircuit

/-
  pathfinding/sp346/lean/Gadget.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_66b7b617.
-/

/-!
# C4: the MAJ3 gadget caps a 1-substitution at 4 gates (GHKK Section 3.2, exact constant)

Replace every input of `f` by the majority of three fresh inputs. If the result, with one input
replaced by any function `ρ` of all inputs, has a binary circuit of size `s`, then the result itself
has one of size `s + 4`: compute the block's majority `m` with four gates,
`((a xor b) and (b xor c)) xor b`, and feed `m` to every position of that block.
-/

namespace SP346Gadget

open PEqualNP.MetaComplexity

/-- One evaluation step of a binary circuit. -/
def step (w : List Bool) (g : BinaryGate) : List Bool :=
  w ++ [g.op (w.getD g.left false) (w.getD g.right false)]

/-- A gate with its two wire indices renamed. -/
def remap (σ : ℕ → ℕ) (g : BinaryGate) : BinaryGate := ⟨g.op, σ g.left, σ g.right⟩

/-- Renaming wires by `σ` (inputs below `N` into the first `N + 4` wires, wire `r ≥ N` to
`r + 4`) commutes with evaluation once the start lists agree under `σ`. -/
theorem rel_foldl (N : ℕ) (σ : ℕ → ℕ) (hσ1 : ∀ r, N ≤ r → σ r = r + 4)
    (hσ2 : ∀ r, r < N → σ r < N + 4) :
    ∀ (gs : List BinaryGate) (wD wC : List Bool), wC.length = wD.length + 4 → N ≤ wD.length →
      (∀ r, wC.getD (σ r) false = wD.getD r false) →
      ∀ r, ((gs.map (remap σ)).foldl step wC).getD (σ r) false = (gs.foldl step wD).getD r false := by
  intro gs
  induction gs with
  | nil => intro wD wC _ _ h r; simpa using h r
  | cons g gs ih =>
    intro wD wC hlen hN h
    simp only [List.map_cons, List.foldl_cons]
    have hv : g.op (wC.getD (σ g.left) false) (wC.getD (σ g.right) false) =
        g.op (wD.getD g.left false) (wD.getD g.right false) := by rw [h, h]
    apply ih
    · simp [step, hlen]
    · simp [step]; omega
    · intro t
      simp only [step, remap]
      rw [hv]
      by_cases ht : t < N
      · have h1 : σ t < wC.length := by have := hσ2 t ht; omega
        rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ (by omega), h]
      · have hs : σ t = t + 4 := hσ1 t (by omega)
        rcases Nat.lt_trichotomy t wD.length with h2 | h2 | h2
        · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h2, h]
        · rw [hs, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
          simp [hlen, h2]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

/-- Majority of three bits. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem maj_xor (a b c : Bool) : maj a b c = xor ((xor a b) && (xor b c)) b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem maj_two (v m : Bool) : maj v m m = m ∧ maj m v m = m ∧ maj m m v = m := by
  cases v <;> cases m <;> decide

/-- `f` with every input replaced by the majority of a block of three. -/
def blockMaj (n : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin (n * 3) → Bool) : Bool :=
  f fun i => maj (x (finProdFinEquiv (i, 0))) (x (finProdFinEquiv (i, 1))) (x (finProdFinEquiv (i, 2)))

theorem getD_ofFn {N : ℕ} (x : Fin N → Bool) (r : ℕ) (hr : r < N) :
    (List.ofFn x).getD r false = x ⟨r, hr⟩ := by
  simp [List.getD_eq_getElem?_getD, hr]

theorem gA {N : ℕ} (x : Fin N → Bool) (l : List Bool) (r : Fin N) :
    (List.ofFn x ++ l).getD r false = x r := by
  rw [List.getD_append _ _ _ _ (by simp), getD_ofFn x r r.isLt]

theorem gA0 {N : ℕ} (x : Fin N → Bool) (r : Fin N) : (List.ofFn x).getD r false = x r :=
  getD_ofFn x r r.isLt

theorem gB {N : ℕ} (x : Fin N → Bool) (l : List Bool) (k : ℕ) :
    (List.ofFn x ++ l).getD (N + k) false = l.getD k false := by
  rw [List.getD_append_right _ _ _ _ (by simp)]; simp

theorem gC {N : ℕ} (x : Fin N → Bool) (l : List Bool) :
    (List.ofFn x ++ l).getD N false = l.getD 0 false := by
  simpa using gB x l 0

theorem gadget (n : ℕ) (f : (Fin n → Bool) → Bool) (p : Fin (n * 3))
    (ρ : (Fin (n * 3) → Bool) → Bool) (s : ℕ)
    (hD : HasBinarySize (n * 3) (fun x => blockMaj n f (Function.update x p (ρ x))) s) :
    HasBinarySize (n * 3) (blockMaj n f) (s + 4) := by
  obtain ⟨D, hDs, hDe⟩ := hD
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 = (finProdFinEquiv.symm p).1 := ⟨_, rfl⟩
  let e : Fin 3 → Fin (n * 3) := fun k => finProdFinEquiv (i0, k)
  let blk : Fin (n * 3) → Fin n := fun r => (finProdFinEquiv.symm r).1
  let σ : ℕ → ℕ := fun r =>
    if hr : r < n * 3 then (if blk ⟨r, hr⟩ = i0 then n * 3 + 3 else r) else r + 4
  let G : List BinaryGate :=
    [⟨xor, (e 0 : ℕ), (e 1 : ℕ)⟩, ⟨xor, (e 1 : ℕ), (e 2 : ℕ)⟩, ⟨and, n * 3, n * 3 + 1⟩,
      ⟨xor, n * 3 + 2, (e 1 : ℕ)⟩]
  refine ⟨⟨G ++ D.gates.map (remap σ), σ D.output⟩, ?_, ?_⟩
  · show (G ++ D.gates.map (remap σ)).length ≤ s + 4
    have : D.gates.length ≤ s := hDs
    simp [G]; omega
  · intro x
    obtain ⟨m, hm⟩ : ∃ m, m = maj (x (e 0)) (x (e 1)) (x (e 2)) := ⟨_, rfl⟩
    let x' : Fin (n * 3) → Bool := fun r => if blk r = i0 then m else x r
    have hσ1 : ∀ r, n * 3 ≤ r → σ r = r + 4 := by
      intro r hr; simp [σ, show ¬ r < n * 3 by omega]
    have hσ2 : ∀ r, r < n * 3 → σ r < n * 3 + 4 := by
      intro r hr; simp only [σ, hr, dite_true]; split_ifs <;> omega
    have hG : G.foldl step (List.ofFn x) =
        List.ofFn x ++ [xor (x (e 0)) (x (e 1)), xor (x (e 1)) (x (e 2)),
          (xor (x (e 0)) (x (e 1)) && xor (x (e 1)) (x (e 2))), m] := by
      simp only [G, List.foldl_cons, List.foldl_nil, step, List.append_assoc, List.cons_append,
        List.nil_append, gA0, gA, gB, gC, List.getD_cons_zero, List.getD_cons_succ, hm, maj_xor]
    have hrel : ∀ r, (G.foldl step (List.ofFn x)).getD (σ r) false =
        (List.ofFn x').getD r false := by
      intro r
      rw [hG]
      by_cases hr : r < n * 3
      · rw [getD_ofFn x' r hr]
        by_cases hb : blk ⟨r, hr⟩ = i0
        · have : σ r = n * 3 + 3 := by simp [σ, hr, hb]
          rw [this, gB]
          simp [x', hb]
        · have : σ r = r := by simp [σ, hr, hb]
          rw [this, List.getD_append _ _ _ _ (by simp; omega), getD_ofFn x r hr]
          simp [x', hb]
      · rw [hσ1 r (by omega), List.getD_eq_default _ _ (by simp; omega),
          List.getD_eq_default _ _ (by simp; omega)]
    have key := rel_foldl (n * 3) σ hσ1 hσ2 D.gates (List.ofFn x') (G.foldl step (List.ofFn x))
      (by rw [hG]; simp) (by simp) hrel D.output
    have hev : (⟨G ++ D.gates.map (remap σ), σ D.output⟩ : BinaryCircuit).eval (List.ofFn x) =
        D.eval (List.ofFn x') := by
      show ((G ++ D.gates.map (remap σ)).foldl step (List.ofFn x)).getD (σ D.output) false =
        (D.gates.foldl step (List.ofFn x')).getD D.output false
      rw [List.foldl_append]; exact key
    rw [hev, hDe x']
    show blockMaj n f (Function.update x' p (ρ x')) = blockMaj n f x
    unfold blockMaj
    congr 1
    funext i
    by_cases hi : i = i0
    · subst hi
      have hp : p = e (finProdFinEquiv.symm p).2 := by
        show p = finProdFinEquiv (i, (finProdFinEquiv.symm p).2)
        rw [hi0, Prod.mk.eta, Equiv.apply_symm_apply]
      have hx' : ∀ k, x' (e k) = m := by
        intro k
        show (if (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1 = i then m else x (e k)) = m
        rw [Equiv.symm_apply_apply, if_pos rfl]
      have hupd : ∀ k, Function.update x' p (ρ x') (e k) =
          if k = (finProdFinEquiv.symm p).2 then ρ x' else m := by
        intro k
        by_cases hk : k = (finProdFinEquiv.symm p).2
        · rw [if_pos hk, hk, ← hp, Function.update_self]
        · rw [Function.update_of_ne, hx', if_neg hk]
          · intro h; apply hk; rw [hp] at h
            exact (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
      change maj (Function.update x' p (ρ x') (e 0)) (Function.update x' p (ρ x') (e 1))
          (Function.update x' p (ρ x') (e 2)) = maj (x (e 0)) (x (e 1)) (x (e 2))
      rw [hupd, hupd, hupd, ← hm]
      obtain ⟨k0, hk0⟩ : ∃ k0, k0 = (finProdFinEquiv.symm p).2 := ⟨_, rfl⟩
      rw [← hk0]
      fin_cases k0 <;> simp [(maj_two (ρ x') m).1, (maj_two (ρ x') m).2.1, (maj_two (ρ x') m).2.2]
    · have hne : ∀ k, finProdFinEquiv (i, k) ≠ p := by
        intro k h; apply hi; rw [hi0, ← h, Equiv.symm_apply_apply]
      have hx' : ∀ k, x' (finProdFinEquiv (i, k)) = x (finProdFinEquiv (i, k)) := by
        intro k
        show (if (finProdFinEquiv.symm (finProdFinEquiv (i, k))).1 = i0 then m else _) = _
        rw [Equiv.symm_apply_apply, if_neg hi]
      simp only [Function.update_of_ne (hne _), hx']

theorem c4 : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (p : Fin (n * 3)) (ρ : (Fin (n * 3) → Bool) → Bool)
    (s : ℕ),
    let h : (Fin (n * 3) → Bool) → Bool := fun x => f fun i =>
      let a := x (finProdFinEquiv (i, 0))
      let b := x (finProdFinEquiv (i, 1))
      let c := x (finProdFinEquiv (i, 2))
      (a && b) || (a && c) || (b && c)
    HasBinarySize (n * 3) (fun x => h (Function.update x p (ρ x))) s →
      HasBinarySize (n * 3) h (s + 4) :=
  fun n f p ρ s hD => gadget n f p ρ s hD

end SP346Gadget

-- End of pathfinding/sp346/lean/Gadget.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_66b7b617
