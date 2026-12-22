# SP395: the theorem of SP392 in Lean 4 + Mathlib

2026-12-21 22:20 UTC, Fable (AI model). Reviewed by Opus (definitions/statements), see DONE.md. Machine-checked: yes, the
whole theorem, with no sorry and no axiom beyond Lean's three standard ones.

## Outcome
`lean/GapMCSPFull.lean` proves the theorem of `side-project392_workdir/PROOF.md` in full: for
every finite monoid S and real c > 2 there is n0 such that for all n >= n0 every program over S of
length at most kappa N log2 n (N = 2^n, kappa = 1/(4 log2(3|S|))) takes the same value on a truth
table of circuit complexity <= n^c and on one of circuit complexity >= 2 n^c. All six steps are
formalized, including the Cai-Lipton sweeping lemma (Step 2) and the asymptotics (Step 6).
Beyond the task: the shorter proof in PROOF.md's closing Remark (added upstream at 21:29 UTC,
after my task was written; by hand there, with one AI review as of 21:35 UTC) is formalized too,
in a general form: every c > 1,
complexity <= n^c against complexity > A n^(c') for arbitrary reals A, c'. So Theorem' of the
Remark, exact MCSP at threshold n^c, and Corollary 1 (bounded-width branching programs, oblivious
and non-oblivious) are machine-checked as well.
Nothing is left with sorry. What is NOT formalized is listed in "Not formalized" below.

## The file
- `lean/GapMCSPFull.lean`: 3601 lines, sha256
  8f1d6933deffc6cc80f7b643ef2189f295d560871971775c7cb1644d9edfd21c, `import Mathlib` only,
  namespace SP395. It contains GapMCSPCore.lean of SP393 (sections Identity, Chain, Segments,
  Counting; the old `complexity` there is replaced, see Definitions).
- Compiled from `pequalnp-proofs/lean` (Lean 4.36.0, the project's Mathlib) with
  `fate run --mem 10G --name l395 -- nice $HOME/.elan/bin/lake env lean FILE`: exit 0, no errors,
  no warnings, about 5 s (unwatermarked file: 3601 lines, sha256 8f1d6933...; the published watermarked file has 3642 lines, hash in SHA256SUMS, and 9 nameCheck linter warnings on the watermark declarations). Output: `lean/GapMCSPFull.out`.
- grep counts in the file: `sorry` 0, `native_decide` 0, `axiom` declarations 0,
  `maxHeartbeats` 0. `decide` is used only in the small examples at the end.
- `#print axioms` (19 theorems, all the same): `[propext, Classical.choice, Quot.sound]` for
  few_reads, sweep_lemma, exists_chain_same, complexity_le_of_support, lt_complexity_of_notMem,
  core, gapMCSP_program_same_value, gapMCSP_program_lower_bound, no_program_decides_gapMCSP,
  gapMCSP_program_lower_bound_fin, exists_hard_subset, core_embed, gapMCSP_program_general,
  gapMCSP_program_lower_bound_of_one_lt, no_program_decides_MCSP,
  gapMCSP_branching_program_lower_bound, no_branching_program_decides_gapMCSP,
  gapMCSP_branching_program_lower_bound_gen, gapMCSP_nonoblivious_bp_lower_bound.
- The file is assembled from `scratch/chunks/*.lean` by `scratch/build.sh`
  (`scratch/c.sh FILE` compiles). `scratch/chunks_v2` is the first complete state (c > 2 only,
  base 4 in Step 2). `scratch/PROOF-snapshot.md` is PROOF.md as I read it at 21:31 UTC
  (with the Remark; the upstream file changed once more at 21:35 UTC, wording only: the statements
  of the theorem and of Theorem' are the same); `scratch/statements.txt` holds the statements of
  the main theorems as they stand in the file.

## Exact final statements
The theorem as in PROOF.md:

    theorem gapMCSP_program_lower_bound (S : Type*) [Monoid S] [Fintype S] (c : ℝ) (hc : 2 < c) :
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : List ((Fin n → Bool) × (Bool → S)),
          (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * Fintype.card S)) * 2 ^ n * Real.logb 2 n →
          ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
            2 * (n : ℝ) ^ c ≤ complexity Xu ∧ progVal P Xv = progVal P Xu

Variants with the same hypotheses (c > 2, proof of Steps 1-6):
- `gapMCSP_program_same_value`: the same with `2 * (n : ℝ) ^ c < complexity Xu` (the "NO
  instances are C(X) > 2 n^c" form of PROOF.md's statement).
- `no_program_decides_gapMCSP`: for every `Acc : Set S`, not both
  `∀ X, complexity X ≤ n ^ c → progVal P X ∈ Acc` and
  `∀ X, 2 * n ^ c ≤ complexity X → progVal P X ∉ Acc`.
- `gapMCSP_program_lower_bound_fin`: positions numbered by `Fin (2 ^ n)`, for ANY bijection
  `idx : Fin (2 ^ n) ≃ (Fin n → Bool)`; tables are `Y : Fin (2 ^ n) → Bool` and their complexity
  is `complexity (fun x => Y (idx.symm x))`.

From the Remark's proof (c > 1):

    theorem gapMCSP_program_general (S : Type*) [Monoid S] [Fintype S] (c : ℝ) (hc : 1 < c)
        (A c' : ℝ) :
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : List ((Fin n → Bool) × (Bool → S)),
          (P.length : ℝ) ≤ 1 / (4 * Real.logb 2 (3 * Fintype.card S)) * 2 ^ n * Real.logb 2 n →
          ∃ Xv Xu : (Fin n → Bool) → Bool, (complexity Xv : ℝ) ≤ (n : ℝ) ^ c ∧
            A * (n : ℝ) ^ c' < complexity Xu ∧ progVal P Xv = progVal P Xu

- `gapMCSP_program_lower_bound_of_one_lt`: the statement of the theorem for every c > 1
  (A = 2, c' = c).
- `no_program_decides_MCSP` (c > 1): no P, Acc within the length bound has
  `∀ X, progVal P X ∈ Acc ↔ complexity X ≤ n ^ c`.
- `gapMCSP_branching_program_lower_bound (w : ℕ) (c : ℝ) (hc : 1 < c)`: for programs
  `P : List ((Fin n → Bool) × (Bool → Fin w → Fin w))` (oblivious, width w) of length at most
  `1 / (4 * Real.logb 2 (3 * (w : ℝ) ^ w)) * 2 ^ n * Real.logb 2 n` there are Xv, Xu as above
  with `bpMap P Xv = bpMap P Xu`; `no_branching_program_decides_gapMCSP` adds a start state and
  an accepting set; `gapMCSP_branching_program_lower_bound_gen` is the same for any finite state
  type.
- `gapMCSP_nonoblivious_bp_lower_bound (w : ℕ) (c : ℝ) (hc : 1 < c)`: for levelled programs
  `P : List ((Fin w → (Fin n → Bool)) × (Fin w → Bool → Fin w))` (in a level `(pos, next)` the
  node s reads position `pos s` and moves to `next s b`) with
  `(w : ℝ) * P.length ≤ 1 / (4 * Real.logb 2 (3 * ((2 * w : ℕ) : ℝ) ^ (2 * w))) * 2 ^ n * Real.logb 2 n`
  there are Xv, Xu as above with `nbpMap P Xv = nbpMap P Xu`.

## Definitions the statements rest on (read these before trusting the statements)
- `progVal P X = (P.map (fun ins => ins.2 (X ins.1))).prod`: a program is the list of its
  instructions (i, f), f : Bool → S; the value is the ordered product. Length = `P.length`.
  The accepting set does not occur in the main statement (it concludes equal values).
- Positions of a truth table are the points `Fin n → Bool` of the cube (N = 2^n of them); a truth
  table is `X : (Fin n → Bool) → Bool`. The `_fin` variant covers numbered positions.
- Circuits (from SP393): a circuit with G gates on n inputs is
  `code : Fin G → Fin 3 × Fin (G + n) × Fin (G + n)`; wires = the n inputs followed by the gates
  in order; kind 0 = AND, 1 = OR, anything else = NOT of its first argument; `evalTable code` =
  value of the LAST wire (for G = 0: the last input).
- New here: `WellFormed code` = gate k reads only wires with index < n + k (inputs and earlier
  gates). `complexity X = sInf {G | ∃ code : Fin G → _, WellFormed code ∧ evalTable code = X}`.
  SP393's `complexity` had no well-formedness condition (a gate reading a not-yet-defined wire
  got `false`), which is fine for lower bounds but would make the upper bound C(X_v) <= n^c
  weaker than stated; with `WellFormed` both bounds are about honest circuits. The counting
  bound still uses the larger class (`tablesAtMost`), via `lt_complexity_of_notMem`.
  `complexity_spec`: for n >= 1 the infimum is attained and is a true minimum.
- Conventions that differ from some textbooks by at most one gate: the output must be the last
  gate; a circuit with no gates computes only the last input; NOT gates count; no constants.
- `Real.logb 2` is log2; `(n : ℝ) ^ c` is the real power.
- `bpMap P X = P.foldl (fun acc ins => ins.2 (X ins.1) ∘ acc) id`: the state map after applying
  the levels in order. `nbpMap P X = P.foldl (fun acc lv => fun s => lv.2 (acc s) (X (lv.1 (acc s)))) id`.
- Small checks of the definitions at the end of the file: a one-gate AND circuit; complexity of
  the last input is 0; complexity of NOT x is exactly 1 (`le_complexity`); the empty program has
  value 1; a two-instruction program over (ℕ, ·).

## Map from Lean to PROOF.md
Constants: `exists_pow_identity` (t, q >= 1 with x^(t+q) = x^t, from non-injectivity of
k ↦ (x ↦ x^k)); `pow_add_mul_eq`.
Step 1 (few reads): `few_reads`: if 2R < N K then more than N/2 positions are read at most K
times (K = floor(2 kappa log2 n) + 1 in `main_at`). The "restriction" of PROOF.md needs no
program transformation here: all inputs used are zero outside the chosen points, and
`emit_tab_congr` is the statement that an instruction's output depends only on the cell of the
point it reads (in particular not at all for positions outside the chosen points). No padding to
"exactly K reads" is needed either.
Step 2 (Cai-Lipton; BS Lemma 4.1): `sweep_lemma`: if every point of J is read at most K times
(K >= 1), there are L points e : Fin L → J (injective) with |J| < 2 (L+1)^(3^(K-1)), cut points
c 0 = 0 <= ... <= c j = R with j <= K, and in each run [c i, c (i+1)) the reads of the points
e a are weakly monotone in a (`Mono`, increasing or decreasing per run). Ingredients:
`exists_chain_two` (Erdős-Szekeres with separate lengths, from the chain lemma's proof,
`card_le_of_no_chain_pi`), `star_or_path` (Cai-Lipton's "p(i) - i >= sqrt" dichotomy),
`extend_last` (one step: on the last run, a subfamily of at least the cube root in size is read
in at most two monotone runs), `sweep_core` (induction on the maximal number of reads, removing
the last read of every point read the maximal number of times).
Step 3 (blocks, chain): `tab e l cells h` (table with ones at points of switched-on cells with
content bit set), `cellsOf g r w` (cells g k with w k = 1), `cut`, `QU`, `QD`, `cutU_*`,
`cutD_*` (where a run crosses a grid threshold), `segVal` (the colour), `sweep_value_up`,
`sweep_value_down` (value of a run on X(w) = prefix · product of segment values · suffix, prefix
and suffix independent of w), `exists_mono_segments_of_le` + `exists_chain` (BS Lemma 3.1, from
SP393), `exists_chain_same`.
Step 4: `prod_map_wordU_eq`, `prod_map_reverse_wordU_eq` (SP393), `range_map_wU/V`, `sweep_same`,
`same_value`.
Step 5: (a) `Builds`, `builds_dnf`, `exists_circuit_of_support`, `complexity_le_of_support`:
at most W ones gives complexity <= W n + n (n >= 2), by an explicit DNF circuit; (b)
`card_fibre_le` (the table of u determines the (t+mq) l content bits of the chain's cells),
`card_tablesAtMost_le`, `exists_avoiding_circuits` (SP393), union bound over all strictly
increasing chains inside `core`; order of choices as in PROOF.md: program, I, contents, colouring,
chain.
`core`: the whole combinatorial argument for one n, with three numeric hypotheses (`hlen`,
`hchain`, `hcount`).
Step 5c and 6: `count_condition`, `chain_condition` (pure natural-number arithmetic with powers
of two), `eventually_bound` (2 + C log2 n · n^beta <= n eventually, beta < 1), `pow_K_le`,
`beta_lt_one`, `clog_le_two_logb`, `exists_l_G`, `grid_exponent_bound`, `main_at`; n0 comes from
`Filter.eventually_atTop` (not explicit).
Remark (second proof): `card_small_half`, `card_supersets_le`, `exists_hard_subset` (claim (R)),
`core_embed`, `embed_count_condition`, `embed_r_bound`, `main_embed_at`,
`gapMCSP_program_general`.
Corollary 1: `bpMap`, `toEnd`, `bpMap_eq_progVal` (a branching program is a program over
`Function.End σ` read in reverse), `gapMCSP_branching_program_lower_bound_gen`; non-oblivious:
`subStep`, `oblOfLevel`, `bpMap_sublevels`, `bpMap_oblOfLevel`, `nbpMap_eq` (each level becomes w
oblivious sublevels on states (node, done flag); sublevel j lets node j move and marks it done,
sublevel 0 also clears the flags), `gapMCSP_nonoblivious_bp_lower_bound`.

## Deviations from PROOF.md (none changes the theorem)
- Step 2 bound: |J| < 2 (L+1)^(3^(K-1)) instead of |I| > |J|^(1/3^K); the factor 2 comes from
  splitting off points that are never read. The order on I is the one the lemma constructs (as
  in the corrected PROOF.md: not numerical position). Runs are weakly monotone, so no "collapse"
  step is needed.
- Grid: L' = floor(L/l) cells, grid points 0..L'; block contents are indexed by the cell (PROOF.md
  notes that indexing by a alone suffices).
- Parameters: K = floor(2k)+1 (PROOF.md: ceil(2k)); l = floor((n^(c-1) - 1)/t) as in PROOF.md;
  G = floor(2 n^c); m = 34 (lam+1) n t with lam = ceil(log2(9 n t l)) instead of
  ceil(16 t n (c log2 n + 3)); circuit count (G+1)(3(G+n)^2)^G (SP393's count over sizes <= G).
- The upper bound is W n + n for n >= 2 (PROOF.md's count has W-1 OR gates, which is not
  meaningful for W = 0; the constant-false table gets 2 gates).
- Remark: (R) is proved by counting subsets, with |R| >= |J|/2 from the complement symmetry of
  subsets instead of |R| >= |J|/4 from a Chernoff bound; W = t + mq with
  m = 1 + lam + (2 lam + 2) G, lam = ceil(log2(G + n + 1)).

## Not formalized
- Corollary 2 (constant-depth formulas with MOD gates, which rests on a cited translation of
  formulas into programs).
- The numeric size of n0 (PROOF.md: about 2^32 for |S| = 2); Lean gives existence only.
- Anything about novelty, scope or locality in PROOF.md / NOTES.md of SP392.

## Leftovers from SP393 kept but not used by the theorems
length_wordU/V, count_true_wordU/V, Sweep/sweepVal/value/value_wordU_eq,
segment_product_reverse, segments_wordU_eq, fibre_le_of_factor.

## Time
Started 2026-12-21 21:15 UTC. Step 2 done 21:40; full theorem (c > 2) first compiled 21:57;
polished (base 3, exact DNF bound, no heartbeat option) 22:07; Remark's proof and general theorem
22:14; non-oblivious corollary and final build 22:19 UTC.

## For a reviewer
- Check the definitions above against the intended model, especially `complexity` (last-gate
  output, NOT gates counted) and `progVal`.
- The statements quantify over ALL programs as lists, of any length within the bound, so the
  empty program and constant programs are included; the conclusion is equality of values.
- `gapMCSP_program_general` is stronger than the tasked theorem and was not in the task; the
  tasked statement is `gapMCSP_program_lower_bound`, whose proof does not use the Remark's proof.
