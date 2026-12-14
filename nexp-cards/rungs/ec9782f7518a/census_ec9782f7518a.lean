import Mathlib
import PEqualNP.Defs.Classes
import PEqualNP.Defs.MetaComplexity

/-
  nexp-cards/rungs/ec9782f7518a/census_ec9782f7518a.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_1403105f.
-/

/-! Card ec9782f7518a: the uniform census verifier, split into a proved part and two named remaining lemmas.
`Rcensus R0 k` is the pair relation built from a NEXP verifier `R0` with exponent `k`:
a transcript for a census `x` of `n + 1` bits is a truth table of `2^n` bits followed by `2^n` slots of
`2^(n^k) + k + 1` bits; the slot of a positive entry must hold a padded witness accepted by `R0`; and the number
of positive entries must be at least the number written in `x`. -/

namespace SP270Census

open PEqualNP.Library PEqualNP.MetaComplexity

/-- The number written by a bit list, least significant bit first. -/
def decodeNat (x : List Bool) : ℕ := x.foldr (fun b acc => 2 * acc + (if b then 1 else 0)) 0

/-- A witness of length at most `B`, padded to exactly `B + 1` bits: the witness, one `true`, then `false`s. -/
def encW (B : ℕ) (w0 : List Bool) : List Bool := w0 ++ true :: List.replicate (B - w0.length) false

/-- The census relation. -/
def Rcensus (R0 : Set (List Bool × List Bool)) (k : ℕ) : Set (List Bool × List Bool) :=
  {p | ∃ n : ℕ, p.1.length = n + 1 ∧ p.2.length = 2 ^ n + 2 ^ n * (2 ^ (n ^ k) + k + 1) ∧
    (∀ y : Fin n → Bool, (p.2.take (2 ^ n)).getD (tableIndex y) false = true →
      ∃ w0 : List Bool, w0.length ≤ 2 ^ (n ^ k) + k ∧
        ((p.2.drop (2 ^ n)).drop (tableIndex y * (2 ^ (n ^ k) + k + 1))).take (2 ^ (n ^ k) + k + 1)
          = encW (2 ^ (n ^ k) + k) w0 ∧ (List.ofFn y, w0) ∈ R0) ∧
    decodeNat p.1 ≤ (Finset.univ.filter fun y : Fin n → Bool =>
      (p.2.take (2 ^ n)).getD (tableIndex y) false = true).card}

/-- **Soundness (proved).** If the census `x` writes the true count, every passing transcript starts with the
exact membership table. -/
theorem sound (L : Language Bool) (R0 : Set (List Bool × List Bool)) (k : ℕ)
    (hL : ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R0)
    (n : ℕ) (S : Finset (Fin n → Bool)) (hS : ∀ y, y ∈ S ↔ List.ofFn y ∈ L)
    (x w : List Bool) (hx : x.length = n + 1) (hc : decodeNat x = S.card) (hR : (x, w) ∈ Rcensus R0 k) :
    2 ^ n ≤ w.length ∧ ∃ U : Finset (Fin n → Bool), U ⊆ S ∧ S.card ≤ U.card ∧
      ∀ y, tableFun n (w.take (2 ^ n)) y = true ↔ y ∈ U := by
  obtain ⟨n', hn', hlen, hwit, hcount⟩ := hR
  have hnn : n' = n := by
    have h1 : x.length = n' + 1 := hn'
    omega
  subst hnn
  refine ⟨?_, Finset.univ.filter (fun y : Fin n' → Bool => (w.take (2 ^ n')).getD (tableIndex y) false = true), ?_, ?_, ?_⟩
  · have h2 : w.length = 2 ^ n' + 2 ^ n' * (2 ^ (n' ^ k) + k + 1) := hlen
    omega
  · intro y hy
    obtain ⟨w0, hw0, _, hmem⟩ := hwit y (Finset.mem_filter.mp hy).2
    rw [hS, hL]
    exact ⟨w0, by rw [List.length_ofFn]; exact hw0, hmem⟩
  · have h3 : decodeNat x ≤ _ := hcount
    rw [hc] at h3
    exact h3
  · intro y
    unfold tableFun
    simp

/-- **Remaining lemma 1 (completeness and size), stated only.** For the true census there is a passing transcript
within the size bound, and the census has `n + 1` bits. -/
def Complete : Prop :=
  ∀ (L : Language Bool) (R0 : Set (List Bool × List Bool)) (k : ℕ),
    (∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ k) + k ∧ (x, w) ∈ R0) →
    ∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Fin n → Bool), (∀ y, y ∈ S ↔ List.ofFn y ∈ L) →
      ∃ x : List Bool, x.length = n + 1 ∧ decodeNat x = S.card ∧
        ∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ (k + 2)) + (k + 2) ∧ (x, w) ∈ Rcensus R0 k

/-- **Remaining lemma 2 (polynomial time), stated only.** The census relation is decidable in polynomial time
whenever the underlying verifier is. -/
def PolyTime : Prop :=
  ∀ (R0 : Set (List Bool × List Bool)) (k : ℕ),
    DecidableInPolyTime encodePair R0 → DecidableInPolyTime encodePair (Rcensus R0 k)

/-- **The split is correct:** the two remaining lemmas give the card's statement, verbatim. -/
theorem card_of_split (h1 : Complete) (h2 : PolyTime) :
    ∀ L : Language Bool, L ∈ PEqualNP.Library.NEXP →
    ∃ (R : Set (List Bool × List Bool)) (a : ℕ),
    PEqualNP.Library.DecidableInPolyTime PEqualNP.Library.encodePair R ∧
    ∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Fin n → Bool),
          (∀ y, y ∈ S ↔ List.ofFn y ∈ L) →
          ∃ x : List Bool, x.length = n+1 ∧
          (∃ w : List Bool, w.length ≤ 2 ^ (x.length ^ a) + a ∧ (x,w) ∈ R) ∧
          ∀ w : List Bool, (x,w) ∈ R → 2 ^ n ≤ w.length ∧
            ∃ U : Finset (Fin n → Bool), U ⊆ S ∧ S.card ≤ U.card ∧
              ∀ y, PEqualNP.MetaComplexity.tableFun n (w.take (2 ^ n)) y = true ↔ y ∈ U := by
  intro L hL
  obtain ⟨R0, k, hdec, hchar⟩ := hL
  refine ⟨Rcensus R0 k, k + 2, h2 R0 k hdec, ?_⟩
  intro n hn S hS
  obtain ⟨x, hx, hc, w, hw, hR⟩ := h1 L R0 k hchar n hn S hS
  exact ⟨x, hx, ⟨w, hw, hR⟩, fun w' hR' => sound L R0 k hchar n S hS x w' hx hc hR'⟩

end SP270Census

-- End of nexp-cards/rungs/ec9782f7518a/census_ec9782f7518a.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_1403105f
