import SP301.Spec
import SP301.PB
import SP300.Main
import SP300.Weil284

/-!
# Hub task 224a65da24ba: the paired-shift test as a circuit of at most `5 k^3` gates per shift
-/

open SP301 SP300 SP282 in
/-- **Hub task 224a65da24ba.** For every field `K` with `2^k` elements, `k ≥ 11`, given in any additive coordinates
`φ`, there is a surjective additive map `L` to `2k - 2` bits computed by at most `3k` gates, and for every shift `s`
a circuit of at most `5 k^3` gates on those bits that accepts at most a third of all triples and more than half of
every line `(x, a x, a^2 x + s)`. The character-sum bound is theorem `X` of `SP300.Weil284` (hub statement
d98ada269fa2). -/
theorem SP301.card_224a : open Finset in
∀ (K : Type) [Field K] [Fintype K] (k : ℕ) (φ : K ≃+ (Fin k → ZMod 2)), 11 ≤ k →
let G := (Bool → Bool → Bool) × ℕ × ℕ; let r := 2*k-2; let q := 2^k;
let R (x : List Bool) (c : List G) :=
 c.foldl (fun (w : List Bool) (g : G) => g.1 (w.getD g.2.1 false) (w.getD g.2.2 false) :: w) x;
let B {n : ℕ} (v : Fin n → ZMod 2) := (List.finRange n).map fun i => decide (v i = 1);
∃ L : K × K × K →+ (Fin r → ZMod 2), Function.Surjective L ∧
 (∃ c : List G, c.length ≤ 3*k ∧ ∃ w : Fin r → ℕ,
  ∀ u j, decide (L u j = 1) = (R (B (φ u.1) ++ B (φ u.2.1) ++ B (φ u.2.2)) c).getD (w j) false) ∧
 ∀ s : K, ∃ c : List G, c.length ≤ 5*k^3 ∧
  let f (y : Fin r → ZMod 2) := (R (B y) c).headD false;
  3*(univ.filter fun u => f (L u) = true).card ≤ q^3 ∧
  ∀ a : K, q < 2*(univ.filter fun x => f (L (x, a*x, a^2*x+s)) = true).card := by
  intro K _ _ k φ hk
  classical
  have h2 : ∀ x : K, x + x = 0 := fun x => φ.injective (by
    rw [map_add, map_zero]; funext i; exact CharTwo.add_self_eq_zero _)
  haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    rw [← one_add_one_eq_two]; exact h2 1)
  have hK : Fintype.card K = 2 ^ k := by rw [Fintype.card_congr φ.toEquiv]; simp
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  haveI : NeZero m := ⟨by omega⟩
  have hW : WeilAt K (m + 1) := X K (m + 1) hK
  obtain ⟨lam, hlam, hd, hl⟩ := SP300.main hK hk hW
  obtain ⟨θ, co, hco⟩ := exists_power_coords K (m + 1) hK
  have nz : ∀ z : K, z ≠ 0 → ∃ i, φ z i = 1 := by
    intro z hz
    by_contra hcon
    apply hz
    apply φ.injective
    rw [map_zero]
    funext i
    have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    exact (h01 (φ z i)).resolve_right (fun h => hcon ⟨i, h⟩)
  obtain ⟨i0, h0⟩ := nz 1 one_ne_zero
  obtain ⟨i1, h1⟩ := nz lam hlam
  exact reduce φ hK lam i0 i1 h0 h1 hd hl (Ntot m) (Ntot_le (by omega))
    (fun s => ⟨_, cAll φ θ co hK lam s i0 i1 hco, fun y => spec φ co hK lam s i0 i1 y⟩)

#print axioms SP301.card_224a
