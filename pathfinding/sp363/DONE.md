# SP363 DONE: Xiao's Proposition 3.2 in Lean

Conditional on unproved spectral hypotheses about most labelings; the proof system is our reading of
Section 2.2 of an unrefereed paper. The proof system is our reading of Section 2.2 of an unrefereed
paper, written without access to the calculus it cites (Pang [11, Definition 8.1]).

Paper: Xiao, arXiv 2612.22450v1, local copy only. No repository (including Xiao's own Lean
formalization), no web source, no Pang paper was opened. No git, nothing posted.

## Status (all eight stages done; no stage stalled; no named hypothesis stands in for a stage)

| Stage | Content | Where |
|---|---|---|
| S1 | `Fm`, `Eqv`, `Step` (15 rules), `Valid`, `Refutation`, size, depth; soundness `no_refutation_of_sat`; refutations `refX` of {x},{¬x} (size 4, depth 1) and `refMod` with MOD gates, `MOD_{p,0}()`, `¬MOD_{p,j}()` and (2.2) (size 31, depth 2); `recAx_first_conjunct` derives a conjunct of (2.1) | Prop32.lean |
| S2 | Boolean evaluation on U: `polyOp_cube_eq`, `polyOp_mul_apply`, `boolEval_U(_mul)` | Prop32.lean |
| S3 | Section 3.1, `exists_minGrowth`, 1 ≤ r ≤ 2, `setDep_Z`, Lemma 3.3 `lemma33` | Prop32.lean |
| S4 | Lemma 3.4 `lemma34` (under h + (p+1)a ≤ D) | Prop32.lean |
| S5 | (3.2) `tPar`/`aPar`, `Bpoly`/`Phi` (3.3), `Phi_eq_sum` (3.4), `isBool_B`, `deg_B`, `card_regsL`, `count_lt_one`, `exists_xi` | Prop32.lean |
| S6 | (A.1) `Setup.A1a/A1b`, (A.2) `Setup.A2`, `exact_kill`, all rules `Setup.step_ok`, Lemma 3.5 `Setup.lemma35` | Prop32.lean |
| S7 | `prop32`, `prop32_width`, `prop32_core` | Prop32.lean |
| S8 | chains q ≥ 3 and q = 2 | ChainTseitin.lean, ChainTseitinQ2.lean |

Files (`lean/`), all compiled with `fate run --mem 10G --name sp363 -- nice lake env lean <file>` from
`pequalnp-proofs/lean` (Lean v4.36.0, Mathlib only), exit 0:

| File | Lines | sha256 | `#print axioms` outputs |
|---|---|---|---|
| Prop32.lean | 3338 | 39fbc05e… | 37, all `[propext, Classical.choice, Quot.sound]`; no warnings |
| ChainTseitin.lean | 10134 | 5dc60883… | 111 (71 from the copied 362 file + 40 ours), all standard; no warnings in our part |
| ChainTseitinQ2.lean | 6457 | 65f133b3… | 68 (28 copied + 40 ours), all standard; no warnings in our part |

Full hashes in `lean/*.sha256`, compiler output in `logs/`. No `sorry`, `native_decide`, `axiom`,
`opaque` or `admit`. Verbatim checks (diff): Prop32.lean l. 30–93 = 362 `Lemma42.lean` l. 577–640;
ChainTseitin.lean l. 1–6782 = 362 `TseitinLocalEval.lean`; ChainTseitinQ2.lean l. 1–3114 = 362
`TseitinLocalEvalQ2.lean`; the SP363 body in both chain files = Prop32.lean from l. 100.

## Final theorems (exact Lean statements)

In `namespace SP363`, with `{K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
[FiniteDimensional K V] {Var : Type} [DecidableEq Var]`:

```lean
theorem prop32 (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)}
    (hF : ∀ C ∈ F, C.card ≤ 3) {D : ℕ} (E : LocalEval K V F D) (hV : 0 < finrank K V)
    (hU : finrank K V ≤ 2 * finrank K E.U) {Fr : Type} (R : Refutation p F Fr) (d : ℕ)
    (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d

theorem prop32_width (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)} (w : ℕ)
    (hF : ∀ C ∈ F, C.card ≤ w) {D : ℕ} (E : LocalEval K V F D) (hV : 0 < finrank K V)
    (hU : finrank K V ≤ 2 * finrank K E.U) {Fr : Type} (R : Refutation p F Fr) (d : ℕ)
    (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    D < max (100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d)
      (((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d + w)

theorem prop32_core (p : ℕ) [Fact p.Prime] [CharP K p] {F : Set (Clause Var)} {D : ℕ}
    (E : LocalEval K V F D) (hV : 0 < finrank K V) (hU : finrank K V ≤ 2 * finrank K E.U)
    {Fr : Type} (R : Refutation p F Fr) (d : ℕ) (hd : 1 ≤ d) (hdepth : R.depth ≤ d)
    (hD1 : (p + 2) * aPar p R.size d ≤ D) (hD2 : 12 * aPar p R.size d ≤ D)
    (hw : ∀ C ∈ F, aPar p R.size d + C.card ≤ D) : False
```

`R` ranges over all refutations of the S1 system (any fresh-variable type `Fr`, any line order,
premises any earlier lines, rules up to `Eqv`). Constants are the paper's: 100, p + 1, p − 1,
⌈4 log(4S+4)⌉ with the natural logarithm, exponent d. `prop32_core` is the sharper form actually
proved.

Chain, q ≥ 3 (`SP363C`, ChainTseitin.lean; `G q o` explicit, `[NeZero q]`):

```lean
theorem chain (hq : 3 ≤ q) (hG : G.Connected) (hn : 2 ≤ Fintype.card ι) (L : ℕ)
    (Ω : Finset (SP361.ELab G q)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * (q : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361.HypBe G q L δF (SP361.toQ G q o x))
    (p : ℕ) [Fact p.Prime] (hpq : ¬ p ∣ q) (β : ι → ZMod q) {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) {Fr : Type}
    (R : SP363.Refutation p (SP362.tseitin G q (SP362B.toO o) β) Fr) (d : ℕ) (hd : 1 ≤ d)
    (hdepth : R.depth ≤ d) :
    L < max (100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d)
      (((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d + max q Δ)

theorem chain_q3 (o : SP361.Orient ι) (hG : G.Connected) (hn : 2 ≤ Fintype.card ι) (L : ℕ)
    (Ω : Finset (SP361.ELab G 3)) {δS δF : ℝ} (hδF : 0 ≤ δF) (hδ : δS + δF ≤ 1 / 2)
    (hcard : (1 - δS) * ((3 : ℕ) : ℝ) ^ G.edgeFinset.card ≤ Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361.HypBe G 3 L δF (SP361.toQ G 3 o x))
    (p : ℕ) [Fact p.Prime] (hp3 : p ≠ 3) (β : ι → ZMod 3) (hΔ : ∀ v, G.degree v ≤ 3)
    {Fr : Type} (R : SP363.Refutation p (SP362.tseitin G 3 (SP362B.toO o) β) Fr) (d : ℕ)
    (hd : 1 ≤ d) (hdepth : R.depth ≤ d) :
    L < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d
```

Chain, q = 2 (`SP363C2`, ChainTseitinQ2.lean; `G` explicit): `chain` (same shape, hypotheses
`hcard : (Fintype.card (SP361A.ELab2 G) : ℝ) ≤ 2 * Ω.card`,
`hΩ : ∀ x ∈ Ω, SP361A.HypA G L (SP361A.toLab G x)`, `hp2 : p ≠ 2`, bound with `max 2 Δ`) and

```lean
theorem chain_deg3 (o : SP362.Orient ι) (hG : G.Connected) (hn : 2 ≤ Fintype.card ι) (L : ℕ)
    (Ω : Finset (SP361A.ELab2 G))
    (hcard : (Fintype.card (SP361A.ELab2 G) : ℝ) ≤ 2 * Ω.card)
    (hΩ : ∀ x ∈ Ω, SP361A.HypA G L (SP361A.toLab G x))
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (β : ι → ZMod 2) (hΔ : ∀ v, G.degree v ≤ 3)
    {Fr : Type} (R : SP363.Refutation p (SP362.tseitin G 2 o β) Fr) (d : ℕ) (hd : 1 ≤ d)
    (hdepth : R.depth ≤ d) :
    L < 100 * (p + 1) * ((p - 1) * ⌈4 * Real.log (4 * R.size + 4)⌉₊) ^ d
```

Hypotheses left open: only 361's spectral hypotheses (`hΩ`, `hcard`) in the chains. The total charge
is not a hypothesis: it is needed only for the statement to be non-vacuous (a satisfiable Tseitin
formula has no refutation), not for the proof.

## Choices where the paper is ambiguous (details and quotes in NOTES.md §2)

1. Set/multiset children and the singleton identification: lists modulo the congruence `Eqv`, at any
   position; rules apply up to `Eqv` (generous reading).
2. Fresh variables: extra atoms with no axioms, B = 0 (the reading the paper's proof handles).
3. Size and depth counted on the written lists.
4. Last line `Eqv` to `⊥`.
5. (2.1)/(2.2) with j ∈ ZMod p, j − 1 in ZMod p, the multiset as a list.
6. B of a disjunction depends on the set of its children's polynomials (|set| ≤ 1: that polynomial or
   0); this makes B respect `Eqv`.
7. One map per distinct children-polynomial set with ≥ 2 members (≤ S maps).
8. Width ≤ 3 = clause cardinality ≤ 3; dim U ≥ dim V/2 as finrank V ≤ 2 finrank U.

## Differences from the paper's proof (marked, no conclusion drawn about the paper)

Nothing failed. Lemma 3.4 holds under h + (p+1)a ≤ D (paper: h + (p+3)a ≤ D). The degree budget
used is (p+2)a, 12a and a + |C| (paper: 5a for (A.2), 15a for the recurrence, within (3.2)). Initial
clauses use a telescoping identity instead of (A.2); width enters only there. (A.2) is formalised for
binary disjunctions; the recurrence uses exact connectives in context (cost 12a).

## Not done

- Pang's calculus (Definition 8.1) was not consulted; whether our reading matches it is open.
- Extension-style fresh variables (with defining axioms) are not covered.
- 350's sub-clause variant (Definition 3.1', bound a + D0 + 1) was not formalised; only width w.
- The spectral hypotheses `HypBe` / `HypA` remain unproved (as in 360–362); nothing about random
  graphs or spectra is proved here.
- For q ≥ 4 (edge clauses of width q) the chain gives the max(…, a + max q Δ) form, not the paper's
  width-three bound.

## Time

Start (PROGRESS.md): pe 18.12.2026 17.49.37 EET. End (PROGRESS.md): pe 18.12.EET 2026 18.53.22 +0200.
Measured wall clock, start to end: 1 h 03 min 45 s.

## Posted and archived

Archived 2026-12-18 in pathfinding/sp363 (watermarked, recompiled, SHA256SUMS; includes the second reader's strength tests). Hub note 82653ef8 on 1e446bfdea06 (texts/note.txt).

Correction note 42311220 on 1e446bfdea06 (texts/correction_1218.txt), after the 6-hourly review.
