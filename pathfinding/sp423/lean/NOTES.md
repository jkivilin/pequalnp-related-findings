# SP423 Lean notes: block-recursion self-reduction of monoid products

Executor: claude-opus-5-5. Started 2026-12-22 16:01 UTC, file complete 16:14 UTC (about 14 min).
Known result (Koucký; Allender–Koucký; Chen–Tell Thm 19); nothing new is claimed.

File: `SelfReduction.lean` (imports only Mathlib), 699 lines including the `#print axioms` block.
sha256 `e9a1d337f013992cc108c1c16b9c8648f22984ad6d2f062a206eb09794187ce4`.
Compile: `fate run --mem 8G --name l423 -- nice bash build.sh` (lake env lean from
pequalnp-proofs/lean, Lean v4.36.0, Mathlib fc4f59e5). No errors, no warnings, 4.8 s wall.
No sorry, no axioms, no native_decide.

## Statements (namespace `SelfReduction`)

Model: `inductive Plan | leaf (m : ℕ) | node (children : List Plan)`;
`arity` (leaf m ↦ m, node ↦ sum), `depth` (leaf ↦ 1, node ↦ 1 + max), `cost c` (leaf m ↦ c m,
node cs ↦ c cs.length + sum), `eval dev` (leaf ↦ dev L; node ↦ dev of the children's values on
consecutive blocks of L split by their arities).

T1
```lean
theorem Plan.eval_eq_prod {M : Type*} [Monoid M] (dev : List M → M) (hdev : ∀ L, dev L = L.prod) :
    ∀ (p : Plan) (L : List M), L.length = p.arity → p.eval dev L = L.prod
theorem Plan.eval_prod_eq_prod {M : Type*} [Monoid M] (p : Plan) (L : List M)
    (h : L.length = p.arity) : p.eval List.prod L = L.prod
```

T2 (`alpha k eps : ℕ → ℝ`, `alpha 0 = alpha 1 = 0`, `alpha (i+2) = (1+eps)/k + (1-1/k) alpha (i+1)`;
`firstIdx k eps := sInf {i | 1 ≤ alpha k eps i}` is D;
`layerReal k eps := log ((1+eps)/eps) / log (k/(k-1))`)
```lean
theorem alpha_succ (k : ℕ) (eps : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    alpha k eps (i + 1) = (1 + eps) / k + (1 - 1 / k) * alpha k eps i
theorem alpha_closed (k : ℕ) (eps : ℝ) {i : ℕ} (hi : 1 ≤ i) :                       -- T2(a)
    alpha k eps i = (1 + eps) * (1 - (1 - 1 / (k : ℝ)) ^ (i - 1))
theorem alpha_layer (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) {i : ℕ} (hi : 1 ≤ i) :           -- T2(b)
    alpha k eps i + k * (alpha k eps (i + 1) - alpha k eps i) = 1 + eps
theorem alpha_strictMono (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) :          -- T2(c)
    StrictMono (fun i => alpha k eps (i + 1))
theorem alpha_tendsto (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) :
    Tendsto (alpha k eps) atTop (𝓝 (1 + eps))
theorem one_le_alpha_succ_iff (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) (j : ℕ) :
    1 ≤ alpha k eps (j + 1) ↔ layerReal k eps ≤ j
theorem firstIdx_eq (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) :
    firstIdx k eps = ⌈layerReal k eps⌉₊ + 1
theorem two_le_firstIdx ... : 2 ≤ firstIdx k eps
theorem one_le_alpha_firstIdx ... : 1 ≤ alpha k eps (firstIdx k eps)
theorem alpha_lt_one_of_lt ... {i : ℕ} (hi : i < firstIdx k eps) : alpha k eps i < 1
theorem inv_le_log_ratio {k : ℕ} (hk : 2 ≤ k) : 1 / (k : ℝ) ≤ log ((k : ℝ) / (k - 1))
theorem firstIdx_sub_one_le (k : ℕ) (hk : 2 ≤ k) (eps : ℝ) (heps : 0 < eps) :
    firstIdx k eps - 1 = ⌈log ((1 + eps) / eps) / log ((k : ℝ) / (k - 1))⌉₊ ∧
      firstIdx k eps - 1 ≤ ⌈k * log ((1 + eps) / eps)⌉₊
```

T3
```lean
theorem blockPlan_spec (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ m → c m ≤ m ^ k)
    (eps : ℝ) (heps : 0 < eps) (n : ℕ) (hn : 1 ≤ n) :
    (blockPlan k eps n).arity = n ∧ (blockPlan k eps n).depth ≤ firstIdx k eps - 1 ∧
      ((blockPlan k eps n).cost c : ℝ) ≤
        ((firstIdx k eps - 1 : ℕ) : ℝ) * 2 ^ (k + 1) * (n : ℝ) ^ (1 + eps)
theorem selfReduction_count (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ m → c m ≤ m ^ k)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ p : Plan, p.arity = n ∧ p.depth ≤ firstIdx k eps - 1 ∧
      (p.cost c : ℝ) ≤ C * (n : ℝ) ^ (1 + eps)
theorem selfReduction (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ m → c m ≤ m ^ k)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ p : Plan, p.arity = n ∧ p.depth ≤ firstIdx k eps - 1 ∧
      (p.cost c : ℝ) ≤ C * (n : ℝ) ^ (1 + eps) ∧
      ∀ (M : Type) [Monoid M] (dev : List M → M), (∀ L, dev L = L.prod) →
        ∀ L : List M, L.length = n → p.eval dev L = L.prod
```

T4
```lean
theorem depthBudget (k : ℕ) (hk : 2 ≤ k) (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ m → c m ≤ m ^ k)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ p : Plan, p.arity = n ∧ p.depth ≤ t ∧
      (p.cost c : ℝ) ≤ C * (n : ℝ) ^ (1 + 1 / (exp ((t : ℝ) / k) - 1))
```

## Map to PLAN.md
- T1: `Plan.eval_eq_prod` (and `eval_prod_eq_prod` for the literal "multiply the children").
- T2(a): `alpha_closed`. T2(b): `alpha_layer`. T2(c): `alpha_strictMono`, `alpha_tendsto`,
  `two_le_firstIdx`, `one_le_alpha_firstIdx`, `alpha_lt_one_of_lt`, `inv_le_log_ratio`,
  `firstIdx_sub_one_le` (the plan's `≤` is proved as `=` for the first bound).
- Construction remark (beta i + k (beta (i+1) - beta i) ≤ 1 + eps): `beta_layer`.
- T3: `blockPlan_spec` (explicit C = (D-1) 2^(k+1)), `selfReduction_count` (the plan's form),
  `selfReduction` (T3 plus T1 for the same plans). Real exponents; T3′ fallback not needed.
- T4: `depthBudget` (t layers, eps = 1/(exp(t/k) - 1)); via `firstIdx_sub_one_le`.

## Deviations
- `eval` takes a black-box device `dev : List M → M`; T1 assumes `dev L = L.prod` for all L.
  `eval_prod_eq_prod` is the case `dev = List.prod`.
- `alpha 0 := 0` is a filler (the plan indexes from 1); `firstIdx` is `sInf`, shown equal to
  `⌈log((1+eps)/eps)/log(k/(k-1))⌉₊ + 1`, which matches the plan's four small cases (D = 2, 5, 10, 8).
- Ceiling bookkeeping differs from Chen–Tell's wording: level i (1 ≤ i ≤ D-1) uses fan-in
  `width i = ⌈n^(beta(i+1) - beta i)⌉` (beta = alpha below D, 1 at D), greedy left-filled blocks,
  so level i has `cdiv n (width i ⋯ width (D-1))` ≤ n^(beta i) + 1 devices. Each level costs
  ≤ 2^(k+1) n^(1+eps); D - 1 levels.
- `depth` counts device levels (leaf = 1). `node []` has depth 1 and cost `c 0`; the T3 plans
  contain no empty blocks for n ≥ 1, so `c 0` is never charged.
- T4 is the inversion of `firstIdx_sub_one_le`; Chen–Tell's displayed 2e² exp(-d/(k d₀)) is not
  targeted (as the plan says).
- Compile command per the task brief (8G, name l423), not the plan's 10G/sp423.

## Not formalized
Bit encoding of monoid elements (Chen–Tell's l = ⌈log |Σ|⌉) and rounding to multiples of l; the
circuit class ("typical"); the promise and its removal (Corollaries 21, 22); Corollary 20.
`cost` charges each device `c (number of inputs)`; this equals the wire count of the composed
circuit when `c` is the given family's wire count, because blocks are disjoint (not proved here,
there is no circuit model).

## #print axioms (final compile)
```
'SelfReduction.Plan.eval_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.Plan.eval_prod_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.alpha_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.alpha_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.alpha_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.alpha_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.firstIdx_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.two_le_firstIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.one_le_alpha_firstIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.alpha_lt_one_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.firstIdx_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.blockPlan_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.selfReduction_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.selfReduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfReduction.depthBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
```
