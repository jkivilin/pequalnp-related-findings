# SP431 Lean: Lb2(k) ≥ k for k ≥ 5 (PROOF.md Theorem 1), Theorem 2 at k = 4, Lemma H

Executor: claude-opus-5-5. File: `GlueSlicesK.lean` (imports only Mathlib, namespace
`GlueSlices`). It is sp422's `GlueSlices.lean` (2214 lines) unchanged apart from the header
docstring, plus the new part `## sp431` at the end (lines 2189–3563, 1375 lines).

## Build
`fate run --mem 8G --name l431 -- nice bash build.sh`; `build.sh` runs
`cd ~/sources/pequalnp/pequalnp-proofs/lean && $HOME/.elan/bin/lake env lean <file>`
(Lean 4.36.0 + that checkout's Mathlib).
- Final file: 3563 lines, sha256
  `2b09b7ac3c4b780bd9f5be8a7fcedadf1002861331a68672ee597e4e414da3b3`.
- Result: exit 0, no errors, no warnings. 7.3 s wall, 7.0 GB peak RSS (warm; the first, cold
  compile took 30 s). `build.log`, `time.log` are from the final run.
- No `sorry`, no `axiom`, no `native_decide`. All 51 `#print axioms` lines are
  `[propext, Classical.choice, Quot.sound]` or a subset (`Circ.toDag_size`, `Circ.toDag_eval`,
  `glue_excess_arith`: `[propext, Quot.sound]`).
- Work time: 2026-12-22 19:52–20:13 UTC, about 21 min (design, 5 compiles, notes).

## Final statements
`TripleCorrectFn S F`: `F` equals the target (`1` iff `|t ∩ S| ≤ 1`) on every triple `t`.
`Circ` = straight-line programs, `Dag` = gate lists (both from sp422); `size` = number of gates.

```lean
theorem triple_lower_bound_k {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) : k ≤ c.size
theorem triple_lower_bound_k_dag {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) : k ≤ c.size

theorem triple_size_bounds_k(_dag) {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S) (hS : S.card = k)
    {b : ℕ} (hb : IsLeast {s | ∃ c : Circ (Inp n) /- Dag -/, TripleCorrectFn S c.eval ∧
      c.size = s} b) : k ≤ b ∧ b ≤ 2 * k - 5 + k % 2

theorem triple_size_exact_five(_dag) (S : Finset (Fin n)) (hS : S.card = 5) (hn : 15 ≤ n) :
    IsLeast {s | ∃ c : Circ (Inp n) /- Dag -/, TripleCorrectFn S c.eval ∧ c.size = s} 5
-- upper half: triple_upper_bound_five, sp424's (V03 ∨ V14) ∧ (V04 ∨ V23) ∧ (V13 ∨ V24)

theorem triple_structure_dag {k : ℕ} (hk : 4 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) (hlt : c.size < k) :
    k = 4 ∧ c.size = k - 1 ∧ ∃ D : Finset (Inp n),
      (∀ inp inp' : Inp n → Bool, (∀ a ∈ D, inp a = inp' a) → c.eval inp = c.eval inp') ∧
      D.card = k ∧
      (∀ a ∈ D, ∃ j l, ∃ h : j < l, (a = .R j l h ∨ a = .V j l h) ∧ j ∈ S ∧ l ∈ S) ∧
      (∀ v ∈ S, (D.filter fun a => v ∈ a.verts).card = 2)
theorem triple_structure_four (hn : 12 ≤ n) (S) (hS : S.card = 4) (c : Circ (Inp n))
    (hc : TripleCorrectFn S c.eval) (hs : c.size ≤ 3) : c.size = 3 ∧ ∃ D, <same four facts>

theorem kraft {α β : Type} [DecidableEq α] (I : Finset β) (φ : β → α → Option Bool)
    (U : Finset α)
    (hsep : ∀ x ∈ U, ∀ z ∈ U, x ≠ z → ∃ i ∈ I, ∃ b, φ i x = some b ∧ φ i z = some (!b)) :
    ∑ x ∈ U, (2⁻¹ : ℚ) ^ (I.filter fun i => (φ i x).isSome).card ≤ 1
theorem Form.lemma_H [DecidableEq α] (U : Finset α) (Φ : Form α)
    (h1 : ∀ x ∈ U, Φ.eval (pt1 x) = true)
    (h0 : ∀ x ∈ U, ∀ z ∈ U, x ≠ z → Φ.eval (pt2 x z) = false) :
    ∑ x ∈ U, (2⁻¹ : ℚ) ^ Φ.leaves x ≤ 1
```
`Form α`: monotone formulas (`var`, `and`, `or`); `pt1 x` = x̄ (0 at x), `pt2 x z` = x̄z̄;
`leaves x` = m_x. Leaves `y_q` with `q ∉ U` are allowed (no `|U| ≥ 2` needed either).

## Map to PROOF.md
| PROOF.md | Lean |
|---|---|
| Step 0: used part, D, monotone in D | `Dag.Reach`, `Dag.exists_used`, `Dag.used_mono` |
| (0.1) slot count `|D| ≤ s' + 1` | `Dag.card_used_le` (`D.card ≤ U.card + 1`) |
| Step 1, both cases | `exists_fresh_pair` (`4 ≤ k`, `3k ≤ n`, `D.card ≤ k`) |
| Step 2 servers | `exists_server` (via sp422 `exists_separating_input`) |
| (3a) | `triple_cover` (sp422's `hcov`, as a lemma) |
| (3b), (E2), (E3) | `cover_tight` (weights with the equality case) |
| (3c), x-inputs | `no_x_input`; the R/V types at k = 4 in `triple_structure_dag` |
| (H1)/(H2) walk | `Dag.walk` (gate list), `Form.exists_sep` (formulas) |
| R_uv on test triples = y_u ∨ y_v | `Inp.side`, `Inp.side_sep`, `Inp.val_of_side` |
| (H3) Hansel's count | `kraft_list`, `kraft` |
| (H4) c_x ≤ m_x | `Dag.card_side_le` (gate list); `Form.count_side_le` (formulas) |
| End of Theorem 1 | `triple_lower_bound_k_dag` via `triple_structure_dag` |
| End of Theorem 2 (k = 4) | `triple_structure_dag`, `triple_structure_four` |

## Deviations from PROOF.md
- Model: the proof runs on `Dag`; `Circ` results go through `Circ.toDag` (size and function
  preserved). Unused gates are not deleted; the proof restricts to the used part (D, U).
- No formula Φ (Section 6). Hansel's count is applied directly to the family
  {read inputs} ∪ {used OR gates} on the test points t_X with fresh w, w': an input R_uv
  (u, v ∈ S) splits u from v like the OR gate y_u ∨ y_v; every other read input splits nothing.
  (H2) is the same walk, done in the gate list. (H4) is replaced by a slot count valid when
  `|D| = |U| + 1` (read-once): #used OR gates splitting at x̄ ≤ #read inputs that are 0 at x̄.
  With the injection of those inputs and the R-inputs splitting at x into D_x, this gives
  c_x ≤ |D_x| ≤ 2 (from `cover_tight`), so k/4 ≤ Σ 2^-c_x ≤ 1. The A/B partition and m_x are
  not used for Theorem 1.
- Theorem 2 comes from the equality case at k = 4 (every c_x = |D_x| = 2, then double
  counting gives |E_a| = 2 for every read input, and a U input is excluded because it neither
  splits nor is 0 at x̄). Not formalized: part (3d) (V/V or {R_uv, V_uv} at a vertex) and an
  explicit "read-once formula" predicate; the statement gives `c.size = k - 1` and `D.card = k`
  instead.
- Lemma H is proved for formulas on their own (`Form.lemma_H`); it is not used by Theorem 1.
  Lemma H' (constant leaves), Lemma K and Theorem 3 are not formalized.

## Gaps in the hand proof
None found. Every step of Theorem 1 that the Lean route uses (Step 0, both cases of Step 1,
the server table of Step 2, (3a)–(3c), (H2), (H3), and (H4) in slot form) compiled as stated.
The Theorem 2 conclusions A = ∅, B = S, |D| = k, k − 1 gates, all inputs R/V on pairs of S
also compiled at k = 4.
