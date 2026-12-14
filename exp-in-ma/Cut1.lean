import Mathlib
import PEqualNP.Defs.Classes
import PEqualNP.Library.Universal.CompileBool
import PEqualNP.Library.Universal.VerifyCPT
import PEqualNP.Library.Universal.SStepCPT
import PEqualNP.Library.Machines.Pairing

/-
  exp-in-ma/Cut1.lean
  From github.com/jkivilin/pequalnp-related-findings (account owner: jkivilin). Proofs written by AI agents (Claude).
  Licence: Apache-2.0. Reuse is welcome; keep this notice and credit the source.
  Watermark wm__gh_jkivilin_f0d6a98c.
-/

/-!
# EXP ⊆ NEXP on the house classes (cut 1 of `CUT.lean`)

The witness is a unary clock. The verifier is the merged interpreter `V` of
`Library/Universal`, run on the code of the decider (`compileBool`) with the witness length as
its budget.
-/

namespace SP83

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal

theorem final_bound (M d : ℕ) : ∃ K, ∀ n, 2 ^ (M * (n + 1) ^ d) ≤ 2 ^ (n ^ K) + K := by
  refine ⟨(M + 2 * d) + 2 ^ (M * 2 ^ d), fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h1 : (n + 1) ^ d ≤ 2 ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : 2 ^ (M * (n + 1) ^ d) ≤ 2 ^ (M * 2 ^ d) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left M h1)
    exact h2.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · have h1 : M ≤ n ^ M :=
      le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hn M)
    have h2 : (n + 1) ^ d ≤ n ^ (2 * d) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by nlinarith) d
    have h3 : M * (n + 1) ^ d ≤ n ^ (M + 2 * d) := by
      rw [pow_add]
      exact Nat.mul_le_mul h1 h2
    have h4 : n ^ (M + 2 * d) ≤ n ^ ((M + 2 * d) + 2 ^ (M * 2 ^ d)) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have h5 : 2 ^ (M * (n + 1) ^ d) ≤ 2 ^ (n ^ ((M + 2 * d) + 2 ^ (M * 2 ^ d))) :=
      Nat.pow_le_pow_right (by norm_num) (h3.trans h4)
    exact h5.trans (Nat.le_add_right _ _)

/-- The clock for a decider with time `2^(n^k) + k` and slowdown `d` is again of that form. -/
theorem clock_bound (d k : ℕ) : ∃ K, ∀ n, d * (2 ^ (n ^ k) + k) + d ≤ 2 ^ (n ^ K) + K := by
  obtain ⟨K, hK⟩ := final_bound (d * k + 2 * d + 1) k
  refine ⟨K, fun n => le_trans ?_ (hK n)⟩
  have h1 : d * k + 2 * d ≤ 2 ^ (d * k + 2 * d) := (Nat.lt_two_pow_self).le
  have h2 : 1 ≤ 2 ^ (n ^ k) := Nat.one_le_two_pow
  have h3 : d * (2 ^ (n ^ k) + k) + d ≤ (d * k + 2 * d) * 2 ^ (n ^ k) := by
    have e1 : d * (2 ^ (n ^ k) + k) + d = d * 2 ^ (n ^ k) + (d * k + d) := by ring
    have e2 : (d * k + 2 * d) * 2 ^ (n ^ k) = d * 2 ^ (n ^ k) + (d * k + d) * 2 ^ (n ^ k) := by ring
    have e3 : d * k + d ≤ (d * k + d) * 2 ^ (n ^ k) := Nat.le_mul_of_pos_right _ h2
    rw [e1, e2]
    omega
  have h4 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have h5 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  calc d * (2 ^ (n ^ k) + k) + d ≤ (d * k + 2 * d) * 2 ^ (n ^ k) := h3
    _ ≤ 2 ^ (d * k + 2 * d) * 2 ^ (n ^ k) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (d * k + 2 * d + n ^ k) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((d * k + 2 * d + 1) * (n + 1) ^ k) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have e : (d * k + 2 * d + 1) * (n + 1) ^ k
            = (d * k + 2 * d) * (n + 1) ^ k + (n + 1) ^ k := by ring
        have : d * k + 2 * d ≤ (d * k + 2 * d) * (n + 1) ^ k := Nat.le_mul_of_pos_right _ h5
        rw [e]
        omega

/-- The verifier: the interpreter on the decider's code, with the witness length as budget. -/
noncomputable def chiC (code : List Bool) (p : List Bool × List Bool) : Bool :=
  V (pairB code (pairB p.1 (mulU p.2 [true])), [])

theorem chiC_poly (code : List Bool) :
    ComputableInPolyTime encodePair Computability.encodeBool (chiC code) := by
  have hG : ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun s : List Bool => pairB code (pairB (unpairB s).1 (mulU (unpairB s).2 [true]))) :=
    cpt_pairB2 (cpt_const code) (cpt_pairB2 cpt_unpairB1 (cpt_mulU2 cpt_unpairB2 (cpt_const [true])))
  have h := cpt_comp cpt_pairB (cpt_comp (cpt_pair hG (cpt_const [])) (cpt_V cpt_sstep))
  have e : (fun p : List Bool × List Bool =>
      V (pairB code (pairB (unpairB (pairB p.1 p.2)).1 (mulU (unpairB (pairB p.1 p.2)).2 [true])),
        [])) = chiC code := by
    funext p
    simp only [unpairB_pairB, chiC]
  rw [← e]
  exact h

/-- Cut 1: deterministic exponential time is inside nondeterministic exponential time. -/
theorem exp_sub_nexp : EXP ⊆ NEXP := by
  rintro L ⟨k, f, hf, cM, htime⟩
  obtain ⟨c, d, hc⟩ := compileBool cM.tm cM.inputAlphabet cM.outputAlphabet
  have hrun : ∀ z : List Bool, ∃ n, n ≤ cM.time z.length ∧
      c.outputsWithin (z.map (fun b => cond b 1 0)) (d * n + d) [bitCode (f z)] := by
    intro z
    obtain ⟨n, hn, hev⟩ : ∃ n, n ≤ cM.time z.length ∧
        (flip bind (Turing.TM2.step cM.tm.m))^[n]
          (some (Turing.initList cM.tm (z.map cM.inputAlphabet.invFun))) =
        some (Turing.haltList cM.tm [cM.outputAlphabet.invFun (f z)]) :=
      ⟨(cM.outputsFun z).steps, (cM.outputsFun z).steps_le_m, (cM.outputsFun z).evals_in_steps⟩
    exact ⟨n, hn, hc z (f z) n hev⟩
  have hV : ∀ (x w : List Bool), chiC (encCode c) (x, w) = true ↔
      c.outputsWithin (x.map (fun b => cond b 1 0)) w.length [1] := by
    intro x w
    have e : mulU w [true] = un w.length := by simp [mulU]
    unfold chiC
    rw [e, V_spec]
    simp only [List.map_nil, List.append_nil, List.length_nil, Nat.zero_le, true_and]
  obtain ⟨K, hK⟩ := clock_bound d k
  refine ⟨{p | chiC (encCode c) p = true}, K,
    ⟨chiC (encCode c), fun _ => Iff.rfl, chiC_poly _⟩, fun x => ?_⟩
  obtain ⟨n, hn, ho⟩ := hrun x
  constructor
  · intro hx
    have hfx : f x = true := (hf x).mp hx
    refine ⟨un (d * n + d), ?_, ?_⟩
    · have h1 : n ≤ 2 ^ (x.length ^ k) + k := hn.trans (htime x.length)
      have h2 : d * n ≤ d * (2 ^ (x.length ^ k) + k) := Nat.mul_le_mul_left d h1
      have h3 := hK x.length
      simp only [un, List.length_replicate]
      omega
    · show chiC (encCode c) (x, un (d * n + d)) = true
      rw [hV]
      rw [hfx] at ho
      simpa [un, bitCode] using ho
  · rintro ⟨w, _, hw⟩
    have hw' : chiC (encCode c) (x, w) = true := hw
    rw [hV] at hw'
    have h1 := Code.outputsWithin_mono c _ (le_max_left w.length (d * n + d)) _ hw'
    have h2 := Code.outputsWithin_mono c _ (le_max_right w.length (d * n + d)) _ ho
    have heq : [1] = [bitCode (f x)] := h1.2.symm.trans h2.2
    apply (hf x).mpr
    cases hb : f x with
    | true => rfl
    | false => rw [hb] at heq; simp [bitCode] at heq

end SP83

#print axioms SP83.exp_sub_nexp

-- End of exp-in-ma/Cut1.lean. Source: github.com/jkivilin/pequalnp-related-findings (jkivilin), Apache-2.0. wm__gh_jkivilin_f0d6a98c
