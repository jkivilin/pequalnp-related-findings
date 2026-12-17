# D5. Ranked hub cards (side project 345)

Statements assume `open PEqualNP.ProofComplexity PEqualNP.Expanders MvPolynomial`. Ranking puts
value for the proof-complexity route (Res(+) -> AC0[p]-Frege -> Frege) first and then
boundedness. None of the statements below is on the merged library as of 17 Dec (checked against
`PEqualNP/ProofComplexity/L001-L075` docstrings); the open board was not checked. The statements
of C3-C9 elaborate as `Prop`s in `lean/SP345Cards.lean`, and C2 in `lean/SP345Tseitin.lean`
(both compile; nothing there is claimed proved except `tseitin_clause_card`).

## C1. Defs ruling: AC0[p]-Frege (Pang Def. 8.1)

Why first: Pang Prop. 8.2, Conneryd Cor. 1.2, Xiao Thm. 1.1 (claimed, 14 Dec 2026) and TR26-316
Thm 8.1 are all about this system, and none can be stated on the hub today (D2). It is the next
rung above Res(+) on the Cook-Reckhow ladder.
Spec to rule on (Pang, arXiv 2610.00837 v2, Def. 8.1, p. 14-15):
- lines: formula trees over variables with gates NOT, unbounded OR, MOD_{p,a} (a in F_p);
  AND as the De Morgan dual; depth counts OR and MOD gates only;
- rules: weakening A / A or B; cut (A or B), (not A or C) / (B or C); merge/unmerge of nested
  ORs; axioms M1 MOD_{p,0}(), M2 not MOD_{p,a}() (a != 0), M3 the MOD recursion, excluded middle;
- size: number of gates including leaves, summed over lines; depth-l system: all lines depth <= l.
Choices to fix in the ruling: OR over a Finset vs a List with an explicit permutation rule;
semantic vs syntactic rules (TR26-316 is semantic, Pang and Xiao syntactic); whether CNF
axioms enter as depth-2 formulas.

## C2. Defs ruling + statement: Tseitin mod 2 and Braun's negative control

Draft definition, compiled [Lean] in `lean/SP345Tseitin.lean` (no sorry):
```lean
def incEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Finset G.edgeSet :=
  Finset.univ.filter (fun e => v ∈ (e : Sym2 (Fin n)))

def tseitin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (χ : Fin n → Bool) :
    Set (Clause G.edgeSet) :=
  {C | ∃ (v : Fin n) (a : G.edgeSet → Bool),
    ((incEdges G v).filter (fun e => a e = true)).card % 2 ≠ (if χ v then 1 else 0) ∧
    C = (incEdges G v).image (fun e => (e, !(a e)))}
```
Statement (Braun Remark 9.4, Tseitin case):
```lean
theorem : ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (χ : Fin n → Bool),
    1 ≤ d → (∀ v, G.degree v ≤ d) →
    (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1 →
    PCRefutable (cnfSystem (tseitin G χ)) d
```
[computed] true at d = 3 for K4, K_{3,3}, prism, Petersen. Proof idea [by hand]: the clause
polynomials at v and the Boolean axioms derive sum_{e at v} X e + χ(v) in degree deg(v); the sum
over v is 1. Follow-on: mod-q version in Pang's encoding (needed for Xiao Thm 1.1, Pang 7.2(b)).

## C3. Exponential Res(+) bound for the complete pigeonhole formula

```lean
theorem : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ π : List (LinClause (Fin (n + 1) × Fin n)),
      IsLinRefutation (PHP (n + 1) n) π → Real.exp (c * n) ≤ π.length
```
[cited: Pang 2610.00837, Thm 7.2(d)]. Bounded: L-pcx-043 gives G with left degree b and
`IsBdryExpander G (n / s₀) 2`; L-pcx-053 with s = n / s₀, D = s / 2 - 1 gives
exp(D^2/(256 b (n+1))) <= 2 |π|; the rest is real arithmetic (b >= 2 follows from expansion of
singletons). The hub today has only superpolynomial (L-pcx-017).

## C4. Bit pigeonhole exp(Omega(n)) in Res(+)

```lean
theorem : ∃ c : ℝ, 0 < c ∧ ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
    ∀ π : List (LinClause (Fin (2 ^ l + 1) × Fin l)),
      IsLinRefutation (BPHP (2 ^ l + 1) l) π → Real.exp (c * 2 ^ l) ≤ π.length
```
[cited: Pang 2610.00837, Thm 7.2(e) and its proof, p. 12-13]. Improves L-pcx-036
(exp(n/(32768 l^2))). Route: affine substitution x_{i,t} -> sum of X(i,v) over neighbours v of i
with bit t of v set, turning a bit-PHP refutation into one of `funGraphPHP G` with O_b(1)
overhead per line (new lemma: Res(+) under affine substitution); then L-pcx-049 (degree),
L-pcx-042 (degree to size), L-pcx-043 (graph). Medium size.

## C5. Braun Theorem 9.1 with a general covering family

```lean
theorem : ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Set (LinClause V)) (J : Type) [Fintype J]
    (A : J → LinClause V) (F : Set (MvPolynomial V (ZMod 2))) (w h k : ℕ)
    (U : Submodule (ZMod 2) (MvPolynomial V (ZMod 2))) (π : List (LinClause V)),
    (∀ j, (A j).card ≤ w) →
    (∀ C ∈ I, ∃ j, ∀ a : V → Bool, LinClauseSat a (A j) → LinClauseSat a C) →
    (∀ v : V, X v * X v + X v ∈ F) →
    (∀ j, (∏ q ∈ A j, ((∑ v ∈ q.1, X v) + if q.2 = true then 1 else 0)) ∈ F) →
    1 ≤ h → 1 ≤ k → h * (k + 1) + 1 ≤ Fintype.card V →
    (∀ f ∈ U, f.totalDegree ≤ k) →
    (∀ f ∈ U, f ≠ 0 → ¬ PCDerivable F (k * (max (2 * h + w) (4 * h + 1) + 1)) f) →
    IsLinDerivation I π → (∅ : LinClause V) ∈ π →
    Module.finrank (ZMod 2) U ≤
      (3 * π.length + Fintype.card J) * (Fintype.card V - h * (k + 1) - 1 + k).choose k
```
[cited: Braun 2609.23015, Thm 9.1]. Generalizes L-pcx-041 (covering family = the CNF itself,
base `cnfSystem`); Helpers/General.lean (245 lines) is the template. Corollary 9.2 then follows
by `SP345.corollary_9_2_of_criterion` [Lean, proved].

## C6. Pang Corollary 1.3 for sets of linear clauses

```lean
theorem : ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Set (LinClause V)) (w D : ℕ)
    (π : List (LinClause V)),
    (∀ C ∈ I, C.card ≤ w) → 32 * w ≤ D → 32 ≤ D →
    ¬ PCRefutable {p | (∃ v : V, p = X v * X v + X v) ∨
        ∃ C ∈ I, p = ∏ q ∈ C, ((∑ v ∈ q.1, X v) + if q.2 = true then 1 else 0)} D →
    IsLinDerivation I π → (∅ : LinClause V) ∈ π →
    Real.exp (c * (D : ℝ) ^ 2 / Fintype.card V) ≤ π.length
```
[cited: Pang, Cor. 1.3, which gives exp(Omega(D^2/n)) only; the constant 2048 belongs to Thm 1.1 for CNFs with D >= max{32, 8w}; review fix 2026-12-17]. Generalizes L-pcx-042 from CNFs to
axioms that are disjunctions of parity equations (Pang's stated form).

## C7. Braun Theorem 5.7 in its stated range

```lean
theorem : ∀ (m l k B : ℕ) (f : MvPolynomial (Fin m × Fin l) (ZMod 2)), 2 ≤ l → 1 ≤ k →
    k ≤ B → 4 * (k - 1) < 2 ^ l → 2 * B ≤ 2 ^ l + 1 → f ≠ 0 → IsRowLinear m l k f →
    ¬ PCDerivable (bitPHPSystem m l) B f
```
[cited: Braun, Thm 5.7: 2B - 1 <= n]. L-pcx-032 needs 2B + 2k <= 2^l + 1. [computed] l = 3,
m = 9, B = 4: L_1, L_2 (and L_3, L_4) are separated, a case L-pcx-032 does not cover.

## C8. Braun Remark 9.4, formalized parts (proofs ready)

```lean
theorem : ∀ (σ : Type) (F : Set (MvPolynomial σ (ZMod 2))) (L : MvPolynomial σ (ZMod 2)),
    L ∈ F → L + 1 ∈ F → L.totalDegree ≤ 1 → PCRefutable F 1
theorem : ∀ (σ : Type) (F : Set (MvPolynomial σ (ZMod 2))) (B : ℕ)
    (U : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))), PCRefutable F B →
    (∀ f ∈ U, f.totalDegree ≤ B) → (∀ f ∈ U, f ≠ 0 → ¬ PCDerivable F B f) → U = ⊥
```
[Lean] proved in `lean/SP345.lean` (`complementary_pair_refutes`,
`separated_eq_bot_of_refutable`), Mathlib + Defs only. Low pathfinding value; cheap.

## C9. Exact PC degree of functional pigeonhole (tightness of L-pcx-027)

```lean
theorem : ∀ N : ℕ, 1 ≤ N → PCRefutable (funPHPSystem (N + 1) N) ((N + 1) / 2 + 1)
```
[computed] N = 3, 4, 5, 6 (degrees 3, 3, 4, 4; L-pcx-027 excludes one less). General N: no
source read for it; may be open or folklore. Unbounded until a construction is known.

Not ranked as cards (need C1/C2 first): Xiao Thm 1.1, Pang Prop. 8.2, Conneryd Cor. 1.2 as cited
statement cards; Uezato-Sonoda needs a Frege definition.
