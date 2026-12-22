# SP409: sp406 Theorem 1 in Lean 4 + Mathlib

2026-12-22 04:42 UTC, Fable (AI model). File: `GlueLowerBound.lean` (920 lines, `import Mathlib` only,
namespace `GlueLowerBound`), sha256
`3b07c178c3dab2139aa76718e62d1cb031eecd8fdc967fbab15046c1ff7cace5`.
Lean 4.36.0 with the Mathlib of pequalnp-proofs/lean. Build: `build.sh` under
`fate run --mem 8G --name l409`; output in `build.log` (exit 0, no errors, no warnings).
No sorry, no axiom declarations, no native_decide.

## What is proved
Source: pequalnp-related-findings/pathfinding/sp406/NOTES.md, Theorem 1 (B2 = C(k,2) - 1 for k >= 2,
n >= k^2), both directions, in two circuit models.

Definitions the statements depend on:
- point = `p : Finset (Fin n)` (the set of ones); `thr t p = decide (t ≤ p.card)`.
- `Inp n`: `x j`, `P j`, `Q j`, `T`, `U j l h`, `R j l h`, `V j l h` with `h : j < l`.
  `Inp.val`: `x j ↦ j ∈ p`, `P j ↦ thr 2 (p \ {j})`, `Q j ↦ thr 3 (p \ {j})`, `T ↦ thr 3 p`,
  `U/R/V j l ↦ thr 1/2/3 (p \ {j, l})`.
- `CorrectFn S F`: for every `p` with `p.card = 2`: `F (fun a => a.val p) = true ↔ Disjoint p S`; for every
  `p` with `p.card = 3`: `F (fun a => a.val p) = true ↔ (p ∩ S).card ≤ 1`.
- `Circ ι` (straight-line program): `out a` or `gate isAnd l r rest` with `rest : Circ (Option ι)`; `none` is
  the new gate. `Circ.eval`, `Circ.size` (number of gates). `Correct S c := CorrectFn S c.eval`.
- `Dag ι` (gate list): `size`, `isAnd : Fin size → Bool`, `left right : (g : Fin size) → ι ⊕ Fin g.val`,
  `out : ι ⊕ Fin size`. `Dag.eval`, `DagCorrect S c := CorrectFn S c.eval`.
Both models: AND/OR of fan-in 2, gates shared freely, no constants, no negation, output = any wire.

Final statements (exact):
```lean
theorem glue_lower_bound {k : ℕ} (hn : k ^ 2 ≤ n) (S : Finset (Fin n)) (hS : S.card = k)
    (c : Circ (Inp n)) (hc : Correct S c) : k.choose 2 - 1 ≤ c.size

theorem glueCircuit_size (S : Finset (Fin n)) : (glueCircuit S).size = S.card.choose 2 - 1
theorem glueCircuit_correct {S : Finset (Fin n)} (hk : 2 ≤ S.card) : Correct S (glueCircuit S)

theorem glue_size_exact {k : ℕ} (hk : 2 ≤ k) (hn : k ^ 2 ≤ n) (S : Finset (Fin n)) (hS : S.card = k) :
    IsLeast {s : ℕ | ∃ c : Circ (Inp n), Correct S c ∧ c.size = s} (k.choose 2 - 1)

theorem glue_lower_bound_dag {k : ℕ} (hn : k ^ 2 ≤ n) (S : Finset (Fin n)) (hS : S.card = k)
    (c : Dag (Inp n)) (hc : DagCorrect S c) : k.choose 2 - 1 ≤ c.size

theorem glueDag_size (S : Finset (Fin n)) : (glueDag S).size = S.card.choose 2 - 1
theorem glueDag_correct {S : Finset (Fin n)} (hk : 2 ≤ S.card) : DagCorrect S (glueDag S)

theorem glue_size_exact_dag {k : ℕ} (hk : 2 ≤ k) (hn : k ^ 2 ≤ n) (S : Finset (Fin n)) (hS : S.card = k) :
    IsLeast {s : ℕ | ∃ c : Dag (Inp n), DagCorrect S c ∧ c.size = s} (k.choose 2 - 1)
```
(`n` is an implicit variable.) The lower bound needs no `2 ≤ k` (for k < 2 it is `0 ≤ size`).
`glueCircuit S` / `glueDag S` = the AND chain over `(S.powersetCard 2).toList.map Rof`, where `Rof e` is the
input `R j l` with `e = {j, l}`, `j < l` (`Rof_spec`).

## Map to the sp406 proof
| sp406 | Lean |
|---|---|
| "a circuit with s gates in which every gate is used reads at most s + 1 inputs" and "the circuit computes a monotone function of its inputs" | `Circ.exists_read_set`, `Dag.exists_read_set`: a set `D` of at most `size + 1` inputs in which `eval` is monotone. Unused gates need no removal: the induction only follows wires that reach the output (`Dag.exists_cut` cuts below gate m; for `Circ` the induction is structural) |
| "each input mentions at most two vertices" | `Inp.verts`, `Inp.card_verts_le` |
| 2 C(k,2) = k^2 - k | `two_mul_choose_two_add : 2 * k.choose 2 + k = k * k` |
| two fresh vertices w, w' outside S | in `lower_bound_of_read_set` (`hSM`, `hcompl`) |
| values of the inputs on q = {w, w'} and b = {i, k, w}; only R_ik is 1 on q and 0 on b | `Inp.sep`, `Inp.eq_R_of_sep` |
| "if it did not read R_ik ... output on b >= output on q" | `exists_separating_input` |
| at least C(k,2) distinct inputs read | end of `lower_bound_of_read_set` (`S.powersetCard 2 ⊆ D.image Inp.verts`) |
| lower bound | `lower_bound_of_read_set` (model-free), `glue_lower_bound`, `glue_lower_bound_dag` |
| upper bound: AND of R_ik over all pairs of S | `glueCircuit`, `glueDag`; `pair_condition`, `triple_condition`; `glueCircuit_correct`, `glueDag_correct` |
| B2 = C(k,2) - 1 exactly | `glue_size_exact`, `glue_size_exact_dag` |
| table of input values (sp401 Section 1) | `x_val`, `P_pair`, `P_triple`, `Q_pair`, `Q_triple`, `T_pair`, `T_triple`, `U_pair`, `U_triple`, `R_pair`, `R_triple`, `V_pair`, `V_triple` (checks of the definitions; not used in the proof) |

## #print axioms (from build.log)
```
'GlueLowerBound.glue_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueLowerBound.glueCircuit_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueLowerBound.glueCircuit_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueLowerBound.glue_size_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueLowerBound.glue_lower_bound_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueLowerBound.glueDag_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueLowerBound.glueDag_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueLowerBound.glue_size_exact_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Differences from the text, and limits
- The inputs U/R/V are indexed by ordered pairs `j < l`, one input per unordered pair. glue5.py also drops
  constant inputs and duplicate truth tables; that changes no size.
- The Lean circuits have no constants; glue5.py has none either.
- Only Theorem 1 is formalized. Theorem 2 and the corollary of sp406 are not.
- Not reviewed by a second model; the file was checked only by the Lean compiler and by a negative test
  of the build script.
