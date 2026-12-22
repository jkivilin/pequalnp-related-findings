# SP449 Lean: sp448 Theorem A, Lb2(k) >= k + log2 k - 3 (k >= 5, n >= 3k)

Executor: claude-opus-5-5. File: `GlueSlicesK4.lean` (imports only Mathlib, namespace `GlueSlices`).
Lines 1-4371 are side-project446's `GlueSlicesK3.lean` byte for byte (sha256 0d7b277f...91736dd,
checked as a prefix); the part `## sp449` is appended (lines 4372-4723, 352 lines).

## Build
`fate run --mem 8G --name l449 -- nice bash build.sh` (`build.sh`: `cd ~/sources/pequalnp/pequalnp-proofs/lean
&& $HOME/.elan/bin/lake env lean <abs path of GlueSlicesK4.lean>`). MemAvailable 25.0 GB before the run.
- Final file: 4723 lines, sha256 `361eded7d378eb8fae174c393486cb6514914a53a0b212b1b90801eca7caf81f`.
- Result: exit 0, no errors, no warnings; 10.1 s wall, 7.2 GB peak RSS (`build.log`, `time.log`).
  The appended part compiled on its first run.
- No `sorry`, `axiom`, `admit`, `native_decide`. 71 `#print axioms` lines (63 old, 8 new), all
  `[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`.

## Final statements (verbatim)
```lean
theorem triple_lower_bound_log_dag {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k ≤ 2 ^ (c.size + 3 - k)
theorem triple_lower_bound_log {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Circ (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k ≤ 2 ^ (c.size + 3 - k)
theorem triple_lower_bound_clog_dag {k : ℕ} (hk : 5 ≤ k) (hn : 3 * k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) (c : Dag (Inp n)) (hc : TripleCorrectFn S c.eval) :
    k + Nat.clog 2 k ≤ c.size + 3
theorem triple_lower_bound_clog  -- the same with `Circ`
```
`c.size + 3 - k` is a true difference (`c.size ≥ k` by `triple_lower_bound_k_dag`). The `clog` form
is `size ≥ ceil(k + log2 k - 3)`, the integer form of PROOF.md's statement. Axioms of all four:
`[propext, Classical.choice, Quot.sound]`.
Helpers: `card_pow_le_two_pow_sum` (Kraft sum <= 1 => |V|^|V| <= 2^(sum), via
`Real.geom_mean_le_arith_mean_weighted`), `add_pow_le_three_pow_mul` ((m+w)^m <= 3^w m^m, via
`Real.add_one_le_exp`, `Real.exp_one_lt_three`), `two_mul_le_two_pow`, `exists_fresh_pair_gen`.

## Map to PROOF.md
| PROOF.md | Lean |
|---|---|
| (1.1) slot identity | `Dag.sum_fanout_le` (E + |D| <= |U| + 1), `exists_used`, `card_used_le` |
| 1.2 Lemma F | `exists_fresh_pair_gen` (threshold k - 2; hypotheses 2|D| + 4 <= n, |D| + k + 2 <= n), discharged from 2a <= 2^a < k with a = size + 3 - k |
| 1.4 Lemma S | `triple_cover` + `card_le_of_cover` on D' = read inputs other than x_j give |D'| >= k; the x_v, v in W, are |W| further inputs: |D| >= k + w |
| 2.1 Kraft with pair leaves | `kraft_live` on V = S \ W |
| 2.2 (2.1) | `cx_le` per vertex (needs no x_j, j in V, read: true by the choice of W), summed: sum_V c_x <= 2|D| + m E |
| 2.3 (i) | `hgW`: k + w <= size + 1 |
| 2.3 (ii) convexity | `card_pow_le_two_pow_sum`: m^m <= 2^(sum_V c_x) |
| 2.3 end | m >= 6: m^m 2^(w(m-4)) <= 2^(ma) and (m+w)^m <= 3^w m^m <= 2^(w(m-4)) m^m, so k <= 2^a; m <= 5: a >= w + 2 >= k - 3, a >= 3 |

## Deviations
- Base: side-project446's `GlueSlicesK3.lean` (per the task), not the sp431 findings copy named in
  PLAN.md; `--mem 8G` (task) instead of PLAN.md's 10G.
- (2.1) is used as sum_V c_x <= 2|D| + m E with E the whole fan-out excess (inputs and gates), not
  2I + mR. With I = |D| + E_in, R = E_gate this is the same bound for m >= 2.
- The end of the proof follows PLAN.md (f) in integers (case split m >= 6 / m <= 5) instead of
  PROOF.md's split at w < log2 k - 2 with ln 2; both give the same contradiction. w = 0 is not a
  separate case, so the labelled fallback (no-x theorem) was not needed and is not stated.
- Extra corollaries `triple_lower_bound_clog(_dag)`.

## Gaps in the hand proof
None found. The case split of PLAN.md (f) and the freshness arithmetic (g) were checked on paper
before formalizing (../PROGRESS.md) and compiled as checked.
