# SP422: sp406 Theorem 2 (the slice bounds) in Lean 4 + Mathlib

2026-12-22 15:55 UTC, Opus 5.5 (claude-opus-5-5), Lean executor for PLAN.md (plan by Fable).
File: `GlueSlices.lean` (2214 lines, `import Mathlib` only, namespace `GlueSlices`), sha256
`54f031571306f64e7f3fdee217e46367b855c4e87caa0e282cdf22a87bf14976`
(follow-up 16:01 UTC adds the pair-step chain of the planner's REVIEW.md item 4; the first
version, 1918 lines, had sha256 `f276483290ee4284f735f4136e71df85a870ec8fe70b03c942f0db41aab750e4`).
Lean 4.36.0 with the Mathlib of pequalnp-proofs/lean. Build: `build.sh` run as
`fate run --mem 8G --name l422 -- nice bash build.sh`; exit 0, no errors, no warnings,
4.1 s wall, peak RSS 6.7 GB; output in `build.log` (only the `#print axioms` lines).
No sorry, no axiom declarations, no native_decide.

## Status, theorem by theorem
| plan item | Lean name(s) | status |
|---|---|---|
| definitions | `PairCorrectFn`, `TripleCorrectFn`, `correctFn_iff` | proved |
| A1 La2 lower | `pair_lower_bound` (Circ), `pair_lower_bound_dag`; `pair_lower_bound'` (n ≥ 2k+1) | proved |
| A2 La2 upper | `pair_upper_bound` (Circ), `pair_upper_bound_dag`; `pair_size_exact`(`_dag`) | proved |
| B1 Lb2 lower | `triple_lower_bound` (Circ), `triple_lower_bound_dag`; `triple_lower_bound'` (n ≥ 3k) | proved, reaches k − 1 |
| B2 Lb2 upper | `triple_upper_bound` (Circ), `triple_upper_bound_dag`; `triple_upper_bound_three_mul` (= 3k − 5) | proved |
| C excess | `glue_excess`, `glue_excess_exists`, `glue_excess_dag`, `glue_excess_arith` | proved |
| extra | `triple_size_bounds`(`_dag`): k − 1 ≤ Lb2 ≤ 4k − 7; `Circ.toDag`, `Circ.toDag_size`, `Circ.toDag_eval` | proved |
| review item 4 (a) | `triple_upper_bound_pairstep`(`_dag`): ≤ 2k − 4; `triple_upper_bound_pairstep_exact`(`_dag`): = 2k − 5 + k % 2 | proved |
| review item 4 (b) | `triple_size_exact_three`(`_dag`): Lb2 = 2 (k = 3, n ≥ 9); `triple_size_exact_four`(`_dag`): Lb2 = 3 (k = 4, n ≥ 12) | proved |
| review item 4 (c) | `triple_size_bounds'`, `triple_size_bounds_dag'`: k − 1 ≤ Lb2 ≤ 2k − 4 (k ≥ 3, n ≥ 3k); `triple_size_bounds_parity`; `triple_lower_bound_dag'` | proved |

B1 reaches k − 1: the proof assumes `c.size < k - 1` (i.e. s ≤ k − 2, as the planner's note
says), so at most k − 1 read inputs and 2k − 2 mentioned vertices; fresh vertices then need
only n ≥ 3k, and the count gives k read inputs, a contradiction.

## Definitions (new)
```lean
def PairCorrectFn (S : Finset (Fin n)) (F : (Inp n → Bool) → Bool) : Prop :=
  ∀ p : Finset (Fin n), p.card = 2 → (F (fun a => a.val p) = true ↔ Disjoint p S)
def TripleCorrectFn (S : Finset (Fin n)) (F : (Inp n → Bool) → Bool) : Prop :=
  ∀ p : Finset (Fin n), p.card = 3 → (F (fun a => a.val p) = true ↔ (p ∩ S).card ≤ 1)
theorem correctFn_iff (S : Finset (Fin n)) (F : (Inp n → Bool) → Bool) :
    CorrectFn S F ↔ PairCorrectFn S F ∧ TripleCorrectFn S F := Iff.rfl
```
`Inp`, `Inp.val`, `thr`, `Circ` (eval, size), `Dag` (eval, size), `CorrectFn`, `Correct`,
`DagCorrect` are sp409's, copied verbatim (sp409 lines 33–905; its `k = 5` example and
`#print axioms` lines are left out, its header docstring is replaced).

## Final statements (exact; `n` is an implicit variable)
```lean
-- A1
theorem pair_lower_bound {k : ℕ} (hn : 2 * k + 2 ≤ n) (S : Finset (Fin n)) (hS : S.card = k)
    (c : Circ (Inp n)) (hc : PairCorrectFn S c.eval) : (k + 1) / 2 - 1 ≤ c.size
theorem pair_lower_bound' {k : ℕ} (hn : 2 * k + 1 ≤ n) (S : Finset (Fin n)) (hS : S.card = k)
    (c : Circ (Inp n)) (hc : PairCorrectFn S c.eval) : (k + 1) / 2 - 1 ≤ c.size
theorem pair_lower_bound_dag {k : ℕ} (hn : 2 * k + 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : PairCorrectFn S c.eval) :
    (k + 1) / 2 - 1 ≤ c.size
-- A2
theorem pair_upper_bound {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ c : Circ (Inp n), PairCorrectFn S c.eval ∧ c.size = (k + 1) / 2 - 1
theorem pair_upper_bound_dag {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ c : Dag (Inp n), PairCorrectFn S c.eval ∧ c.size = (k + 1) / 2 - 1
theorem pair_size_exact {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) :
    IsLeast {s : ℕ | ∃ c : Circ (Inp n), PairCorrectFn S c.eval ∧ c.size = s}
      ((k + 1) / 2 - 1)
-- (pair_size_exact_dag: the same with Dag)
-- B1
theorem triple_lower_bound {k : ℕ} (hk : 3 ≤ k) (hn : 10 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k - 1 ≤ c.size
theorem triple_lower_bound' {k : ℕ} (hk : 3 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k - 1 ≤ c.size
theorem triple_lower_bound_dag {k : ℕ} (hk : 3 ≤ k) (hn : 10 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k - 1 ≤ c.size
-- B2
theorem triple_upper_bound {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size ≤ 4 * k - 7
theorem triple_upper_bound_three_mul {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n))
    (hS : S.card = k) :
    ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = 3 * k - 5
theorem triple_upper_bound_dag {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ c : Dag (Inp n), TripleCorrectFn S c.eval ∧ c.size ≤ 4 * k - 7
theorem triple_size_bounds {k : ℕ} (hk : 3 ≤ k) (hn : 10 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k - 1 ≤ b ∧ b ≤ 4 * k - 7
-- (triple_size_bounds_dag: the same with Dag)
-- C
theorem glue_excess {k : ℕ} (hk : 3 ≤ k) (hn : k ^ 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {g a b : ℕ}
    (hg : IsLeast {s : ℕ | ∃ c : Circ (Inp n), Correct S c ∧ c.size = s} g)
    (ha : IsLeast {s : ℕ | ∃ c : Circ (Inp n), PairCorrectFn S c.eval ∧ c.size = s} a)
    (hb : IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k.choose 2 - 5 * k ≤ g - a - b
theorem glue_excess_exists {k : ℕ} (hk : 3 ≤ k) (hn : k ^ 2 ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) :
    ∃ g a b : ℕ,
      IsLeast {s : ℕ | ∃ c : Circ (Inp n), Correct S c ∧ c.size = s} g ∧
      IsLeast {s : ℕ | ∃ c : Circ (Inp n), PairCorrectFn S c.eval ∧ c.size = s} a ∧
      IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b ∧
      k.choose 2 - 5 * k ≤ g - a - b
theorem glue_excess_arith {k : ℕ} (hk : 3 ≤ k) :
    k.choose 2 - 5 * k ≤ k.choose 2 - 1 - ((k + 1) / 2 - 1) - (4 * k - 7)
-- (glue_excess_dag: glue_excess with Dag and DagCorrect)
-- compiler
theorem Circ.toDag_size {ι : Type} (c : Circ ι) : c.toDag.size = c.size
theorem Circ.toDag_eval {ι : Type} (c : Circ ι) : c.toDag.eval = c.eval
-- pair-step chain (review item 4)
theorem triple_upper_bound_pairstep {k : ℕ} (hk : 3 ≤ k) (S : Finset (Fin n))
    (hS : S.card = k) :
    ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size ≤ 2 * k - 4
theorem triple_upper_bound_pairstep_exact {k : ℕ} (hk : 2 ≤ k) (S : Finset (Fin n))
    (hS : S.card = k) :
    ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = 2 * k - 5 + k % 2
-- (triple_upper_bound_pairstep_dag, triple_upper_bound_pairstep_exact_dag: the same with Dag)
theorem triple_lower_bound_dag' {k : ℕ} (hk : 3 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) : k - 1 ≤ c.size
theorem triple_size_bounds' {k : ℕ} (hk : 3 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k - 1 ≤ b ∧ b ≤ 2 * k - 4
-- (triple_size_bounds_dag': the same with Dag)
theorem triple_size_bounds_parity {k : ℕ} (hk : 3 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) {b : ℕ}
    (hb : IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} b) :
    k - 1 ≤ b ∧ b ≤ 2 * k - 5 + k % 2
theorem triple_size_exact_three (S : Finset (Fin n)) (hS : S.card = 3) (hn : 9 ≤ n) :
    IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} 2
theorem triple_size_exact_four (S : Finset (Fin n)) (hS : S.card = 4) (hn : 12 ≤ n) :
    IsLeast {s : ℕ | ∃ c : Circ (Inp n), TripleCorrectFn S c.eval ∧ c.size = s} 3
-- (triple_size_exact_three_dag, triple_size_exact_four_dag: the same with Dag)
```

### Pair-step chain (review item 4), construction in Lean
`Vpair a b` is `V_ab` in either order (`Rpair` as for A2); `Rpair_triple`, `Vpair_triple` give
their values on triples. `pairChain r w q f z L` processes `L` two vertices at a time:
`[]` outputs `f`; `[v]` is `(f ∧ Q_v) ∨ z` (2 gates); `[u, v]` is `(f ∧ V_uv) ∨ (z ∧ R_uv)`
(3 gates); `u :: v :: x :: rest` adds those 3 gates and `z' = z ∧ V_uv` (4 gates) and recurses.
`pairChain_size`: `2 * L.length + L.length % 2 - 1`. `pairChain_eval`: the output is
`(f ∧ none of L in t) ∨ (z ∧ at most one of L in t)` when `z → f`, the same invariant as
`tripleChain_eval`. `pairStepCircuit S` starts with `f = R_{v₁v₂}`, `z = V_{v₁v₂}` over
`S.toList` (`pairStepCircuit_size`: `2 * k + k % 2 - 5`; `pairStepCircuit_correct` for
`2 ≤ k`). The Dag versions go through `Circ.toDag`. This matches tools/pairstep_check.py
(2, 3, 6, 7, 10, 11 gates for k = 3..8).
All subtractions are truncated (ℕ). C is stated for k ≥ 3, the range of B2; `glue_excess`
says nothing for k ≤ 11, where `k.choose 2 - 5 * k = 0`. Not formalized: sp406's ratio claim
B2 / (La2 + Lb2) ≥ (k − 1)/9 (the plan's C does not ask for it).

## Map to the sp406 proof (NOTES.md "Proof of Theorem 2")
| sp406 | Lean |
|---|---|
| "a circuit with s gates reads at most s + 1 inputs", monotone in them | sp409's `Circ.exists_read_set`, `Dag.exists_read_set` |
| values of an input not mentioning w, w' on the good and bad points | `Inp.val_congr`: an input's value depends only on \|p\| and p ∩ verts (one lemma instead of per-input tables); `Inp.val_congr_two` for inputs with two vertices (U, R, V) |
| La2 lower: separating input for {w, w'} vs {i, w} is P_i or some R_il | `Inp.mem_verts_of_sep_pair` (it mentions i) |
| La2 lower: two fresh outside vertices, each i ∈ S mentioned, so s + 1 ≥ ⌈k/2⌉ | `pair_lower_bound_of_read_set` (S ⊆ mentioned vertices, \|mentioned\| ≤ 2\|D\|) |
| La2 upper: AND of R_p over a perfect matching, plus P_i if k odd | `matchInputs` over `S.toList` (consecutive pairs, `Rpair`), `pairCircuit` = `Circ.andAll`, `pairDag` = `Dag.andChain` |
| Lb2 lower: good {i, w, w'} vs bad {i, k', w}; separating input is Q_k', R_ik' or V_k'l, l ≠ i | `Inp.mem_verts_of_sep_triple` (it mentions k'); `Inp.not_mem_verts_of_sep_triple_two` (one input separating (i, k') and (i', k'), i ≠ i', does not mention i: "a single R_ik' serves only i; a single V_k'l fails for i = l") |
| Lb2 lower: each k' served by one input with no other S-vertex, or by two inputs | `hcov` inside `triple_lower_bound_of_read_set` (uses k ≥ 3) |
| Lb2 lower: corrected count \|I1\| + \|I2\| ≥ k | `card_le_of_cover`: each read input gives weight 2/\|E ∩ S\| to each of its S-vertices (≤ 2 in all), each S-vertex receives ≥ 2; same count as \|I1\| ≥ a, \|I1\| + 2\|I2\| ≥ 2k − a |
| Lb2 lower: "suppose s ≤ k − 3" | refuted from s ≤ k − 2 (`by_contra` on `k - 1 ≤ s`), so k − 1 is reached |
| Lb2 upper: prefix/suffix ANDs of Q, k − 1 ORs, 4k − 7 gates | different construction (see below), 3k − 5 gates |
| corollary: B2 − La2 − Lb2 ≥ C(k,2) − 5k | `glue_excess` from `glue_size_exact` (sp409), A2, B2 |

## Deviations from PLAN.md
- B2 construction: not the prefix/suffix one. A recursive chain over an enumeration
  v1, v2, … of S with wires f = "at most one of the vertices so far is in t" and
  z = "none is": start f = Q1 ∨ Q2, z = Q1 ∧ Q2; each next vertex v gives f' = (f ∧ Q_v) ∨ z,
  z' = z ∧ Q_v (3 gates; the last vertex only f', 2 gates). Total 2 + 3(k − 3) + 2 = 3k − 5
  gates (`tripleChain`, `tripleCircuitOfList`, `tripleCircuit`). It is built directly in the
  Circ model (straight-line form, no wire-index bookkeeping) and moved to Dag with the
  general compiler `Circ.toDag`. Since 3k − 5 ≤ 4k − 7 for k ≥ 2, B2 holds as stated, and
  `triple_upper_bound_three_mul` gives Lb2 ≤ 3k − 5 for k ≥ 3, smaller than sp406's 4k − 7
  (k = 3: 4 gates, ((Q1 ∨ Q2) ∧ Q3) ∨ (Q1 ∧ Q2)).
- A2's matching pairs consecutive elements of `S.toList` instead of `Finset.sort`.
- A1 and B1 are stated with the plan's hypotheses (n ≥ 2k + 2, n ≥ 10k); the proofs use
  only n ≥ 2k + 1 and n ≥ 3k, stated as `pair_lower_bound'` and `triple_lower_bound'`.
- A2 is stated for k ≥ 1 (the plan's range); `pair_size_exact` gives La2 exactly for k ≥ 1
  and n ≥ 2k + 2 (sp406 states it for k ≥ 2).
- Beyond the plan: Dag versions of A2, B2, C, `triple_size_bounds`, and `Circ.toDag`.

## Small cases (checked by hand before proving)
A1/A2: k = 1, 2 give 0 (P_i, R_ij); k = 3, 4 give 1 (a single input covers at most two
vertices of S). B1: k = 2 has a size-0 triple circuit (R_uv), so k ≥ 3 is needed; at k = 3,
B1 gives 2, matching sp406's k = 3 SAT data at n = 9 (size 1 UNSAT, size 2 SAT; covered by
`triple_lower_bound'`, which needs only n ≥ 9). Lean instances at the end of the file:
k = 3, n = 30 (B1, Circ) and k = 5, n = 12 (A1, Dag).

## Axioms (build.log)
```
'GlueSlices.correctFn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.pair_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.pair_lower_bound'' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.pair_lower_bound_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.pair_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.pair_upper_bound_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.pair_size_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.pair_size_exact_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_lower_bound'' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_lower_bound_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_upper_bound_three_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.glue_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.glue_excess_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.glue_size_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.glue_size_exact_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.Circ.toDag_size' depends on axioms: [propext, Quot.sound]
'GlueSlices.Circ.toDag_eval' depends on axioms: [propext, Quot.sound]
'GlueSlices.triple_upper_bound_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_size_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_size_bounds_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.glue_excess_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.glue_excess_arith' depends on axioms: [propext, Quot.sound]
```

Follow-up axioms (build.log, last 12 lines):
```
'GlueSlices.triple_upper_bound_pairstep' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_upper_bound_pairstep_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_upper_bound_pairstep_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_upper_bound_pairstep_exact_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_lower_bound_dag'' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_size_bounds'' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_size_bounds_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_size_bounds_dag'' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_size_exact_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_size_exact_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_size_exact_three_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlueSlices.triple_size_exact_four_dag' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Time (measured)
15:42 UTC start of writing, 15:52 first sorry-free build of A1, A2, B1, B2, C (third
compile), 15:54 final build with the compiler and Dag versions (six compiles in all, about
4 s each). Follow-up (pair-step chain): written 15:58–16:01 UTC, compiled on the first
try apart from one unused simp argument; final build 16:01 UTC, exit 0, no warnings.
