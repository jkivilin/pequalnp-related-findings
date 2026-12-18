# SP362 notes: Xiao's Lemma 4.2 for any graph

Source: arXiv 2612.22450 v1, local text `side-project349_workdir/papers/arxiv_2612.22450.txt`. Page
numbers are the PDF page numbers. Lean: `lean/Lemma42.lean` (namespace `SP362`).

## 1. Definitions against the paper

| Paper (page) | Quoted text | Lean |
|---|---|---|
| p.3, incidence matrix | "Let B be the incidence matrix of G_b, with +1 at the tail of each edge and −1 at the head. We use this convention for both flows Bf and gradients (B^⊤g)_e = g_tail − g_head." | `Orient` (as in 361: a tournament relation `r`, with `r i j` meaning tail `i` and head `j`), `cobVal`, `cob g` (= B^⊤g), `Bv v = cob (Pi.single v 1)` (= row v of B, so `B_{v,e} = Bv v e`) |
| p.3, variables | "The variable x_{e,a} represents the assertion that edge e carries flow a ∈ Z/qZ." | `TVar G q := G.edgeSet × ZMod q` |
| p.3, clause 1 | "For each edge e, include ⋁_a x_{e,a} and all ¬x_{e,a} ∨ ¬x_{e,a'} for a ≠ a'." | `edgePos e`, `edgePair e a a'` |
| p.3, clause 2 | "For each vertex v and each tuple (a_e)_{e∋v} with Σ_{e∋v} B_{v,e} a_e ≠ β_v, include ⋁_{e∋v} ¬x_{e,a_e}." | `vertexCl v y`, condition `∑ e ∈ incE G v, Bv v e * y e ≠ β v`. A tuple is the restriction of a full labelling `y`; `incE G v` is the set of edges at `v` |
| p.3, charge | "Fix a charge β ∈ (Z/qZ)^V of total sum one." | `β : ι → ZMod q`. **No sum condition** (see §3) |
| p.4, f_C | "For a clause C, let f_C be its violation polynomial. It is the product of 1 − x_i for positive literals and x_i for negative literals." | `fC K C : MvPolynomial Var K`. `Clause Var := Finset (Var × Bool)` |
| p.4, Definition 3.1 | "linear maps T_i : V → V, one for each variable, and a subspace U ≤ V … 1. For u ∈ U, the value of T_{i_s}⋯T_{i_1}u for s ≤ D depends only on the set {i_1,…,i_s}. 2. For every clause C of F, we have deg f_C ≤ D and f_C(T)u = 0 for all u ∈ U." | `structure LocalEval K V F D` with fields `T`, `U`, `setDep` (all words `w, w'` of length ≤ D with equal `toFinset`, including words with repeated letters), `deg` (`totalDegree`), `kill` |
| p.4, evaluation at T | "To evaluate a polynomial at T, fix an order for the factors of each monomial. On U, all orders give the same answer through degree D." | `polyOp ord T f`; `kill` uses `canonOrd`; `polyOp_order_indep` proves the remark for any order `ord` |
| p.4, "nonzero finite-dimensional space over a field K of characteristic p" | | `V = Omega → K` is finite-dimensional; nonzero is part of the conclusion (`0 < finrank V`); characteristic `p` in `lemma42_charP` |
| p.7, potentials | "A potential is a vertex function modulo addition of a constant." | `cands g` (the q representatives `g + cst k`) |
| p.7, (4.1) | "s(c + B^⊤g) = s(c) + [g]" | `XEquiv`: `∀ x g, ∃ t, ∀ i, s (x + cob g) i = s x i + g i + t`, with `s : ELab → ι → ZMod q` (a representative-valued function; the same definition as 361) |
| p.7, (4.2) | "‖s(c + a) − s(c)‖_0 ≤ n/20 for every a with \|supp a\| ≤ L" | `XGood L s x`: for `\|esupp a\| ≤ L`, some constant `t` with `#{i : s(x+a) i − s x i ≠ t} ≤ n/20` (reals; identical to 361's `XGood`, bridged by `SP362B.XGood_iff`) |
| p.8, Ω | "Let V have basis v[c] over K indexed by the quotient Ω = (Z/qZ)^E / im B^⊤." | `Omega := ELab ⧸ cobRange`, `V := Omega → K`, `vb K w = Pi.single w 1` |
| p.8, ν | "For each potential choose a representative ν of minimum support, breaking ties once for each class." | `nu g := minRep (cands g)`: a minimum-support element chosen from the finite set `cands g`, which depends only on the class, so `nu (g + cst k) = nu g` (`nu_add_cst`) |
| p.8, (4.3) | "X_e v[c] = ω^{β·ν(s(c+e)−s(c))} v[c+e]" | `Xop e`, scalar `phi e w` computed at the representative `Quotient.out w`; `Xop_vb`: the formula holds for every representative `c` (by (4.1), `phi_cls`) |
| p.8, U | "Let U be the span of the good classes." | `Usp K L` = span of `vb w` with `XGood L s (Quotient.out w)`; goodness is class-invariant (`good_shift_iff`) |
| p.8, d_c | "Put d_c(a) = ν(s(c + a) − s(c)) for \|supp a\| ≤ L." | `dd s c a` |
| p.8, (4.4) | "X_{e_k}⋯X_{e_1} v[c] = ω^{β·d_c(a)} v[c+a]" | `eq44` (any list of edges with ≤ L distinct ones), `eq44_perm` (reordering), `eq44_pow_q` (powers mod q) |
| p.8, (4.5) | "∏_{e∋v} X_e^{B_{v,e}} = ω^{β_v} I on U, where exponents are represented by integers in {0,…,q−1}" | `eq45` (exponent `(Bv v e).val`) |
| p.8, (4.6) | "T_{e,a} = q^{−1} Σ_{j=0}^{q−1} ω^{−aj} X_e^j … the T_{e,a} are orthogonal idempotents summing to I, and X_e T_{e,a} = ω^a T_{e,a}" | `Tsh (e,a) := tt q ω (Xop e) a`; `eq46_orth`, `eq46_idem`, `eq46_sum`, `eq46_shift` (all on U) |
| p.7, Lemma 4.2 | "for all sufficiently large b the formula F_{b,q} has a local evaluation through degree L in characteristic p with dim U ≥ dim V/2" | `lemma42`, `lemma42_L` (D = L), `lemma42_charP` |

## 2. Proof architecture

- **Why V is a quotient.** (4.5) needs `v[c + B^⊤1_v] = v[c]`. On `ELab → K` these would be
  different basis vectors and (4.5) fails, so the basis must be indexed by Ω, as in the paper.
- **Transfer map.** For a good `c`, `Psi c : K[(Z/q)^E] → V`, `[a] ↦ ω^{β·d_c(a)} v[c+a]`. On the
  submodule `MS S` (elements supported on labellings inside an edge set `S` with `|S| ≤ L`),
  `X_e (Psi c P) = Psi c (x_e P)` for `e ∈ S` (`Xop_Psi`, from the telescoping identity
  `nu_diff`). So every word with ≤ L distinct edges acting on `v[c]` is computed in the
  commutative group algebra (`word_Psi`). The Fourier identities are proved once, for an
  element `x` with `x^q = 1` of any `K`-algebra (`x_mul_tt`, `tt_mul_tt`, `sum_tt`), and used in
  the group algebra (`tA_*`). Property 1 then holds on `v[c]` because `tA` elements are
  commuting idempotents (`list_prod_idem`), and by linearity on U.
- **Vertex step.** `dd_vertex`: `d_c(a + B^⊤1_v) = d_c(a) + 1_v` whenever both arguments have
  support ≤ L. In the group algebra `[B^⊤1_v] · P` transfers to `ω^{β_v} Psi c P`
  (`Psi_Bv`), giving `(ω^{Σ B_{v,e}a_e} − ω^{β_v}) ∏ T_{e,a_e} = 0` (`Psi_vertex_zero`), which
  is the paper's last display on p.8.
- **Uniqueness step.** The paper's "two representatives of support less than n/2 … coincide"
  is used as `eq_of_small`: two representatives whose supports add up to less than n coincide.
  In `nu_diff` the supports are ≤ n/20 and ≤ n/10 (only n > 0 needed); in `dd_vertex` they are
  ≤ n/20 and ≤ n/20 + 1, which needs n ≥ 2.
- **dim U ≥ dim V/2.** `card_good`: #good labellings = |im B^⊤| · #good classes;
  `card_ELab_eq`: |(Z/q)^E| = |Ω| · |im B^⊤|. Hence the hypothesis "at least half the labellings
  are good" gives `dim V ≤ 2 dim U` (`half_dim`). This is the paper's "All fibers of the quotient
  have equal size".

## 3. Findings

1. **No step fails for a general graph with n ≥ 2.** The proof of Lemma 4.2 goes through on any
   finite simple graph, with any orientation and any charge.
2. **Connectivity is not a hypothesis but a consequence.** For q ≥ 2, (4.1) forces G to be
   connected (`connected_of_XEquiv`: the indicator g of a component has B^⊤g = 0, so (4.1)
   makes g constant).
3. **The total charge is not used.** `lemma42` holds for every `β : ι → ZMod q`. The paper uses
   "total sum one" only for unsatisfiability (p.3, "Summing the vertex equations would give
   0 = 1") and so for Theorem 1.1 via Proposition 3.2; with charge sum zero the CNF is
   satisfiable and Proposition 3.2 then says no refutation exists, which is consistent.
4. **n ≥ 2 is needed, and the paper's uniqueness step is where it fails for n = 1.** With one
   vertex and β ≠ 0, s = 0 satisfies (4.1), every labelling is good, yet no local evaluation
   with `0 < dim V ≤ 2 dim U` exists, since the vertex clause is the empty clause with
   f_C = 1 (`one_vertex_U_bot`, `one_vertex_counterexample`). The failing step: "d_c(a) = 1_v
   by equivariance" for a = B^⊤1_v. For n = 1 the class of 1_v is the class of 0 and ν picks 0.
   The one-vertex graph is connected, so "any connected graph" needs n ≥ 2.
5. **Small graphs are vacuous.** If some vertex has degree ≤ L, a good labelling forces n ≥ 20
   (`good_forces_large`): a = B^⊤1_v gives s(c+a) − s(c) = 1_v + const, at distance 1 from the
   constants, and with n ≥ 2 the bound n/20 forces 1 ≤ n/20. So with n < 20 and all degrees
   ≤ L, no labelling is good and the hypothesis of the lemma fails (`lemma42_vacuous_small`).
   Triangle and 4-cycle: vacuous, no tiny instance exists to test.
6. **Exact relation between D, L and degree.** `lemma42` needs `D ≤ L`, `q ≤ D` and
   `deg v ≤ D` for all v (n ≥ 2 as above):
   - `D ≤ L`: a word of length ≤ D uses ≤ L distinct edges, which (4.4) requires.
   - `q ≤ D`: the edge clause ⋁_a x_{e,a} has width q. The pair clauses have width 2 ≤ q.
   - `deg v ≤ D`: the vertex clauses have width deg v; this also gives deg v ≤ L for (4.5).
   The last two are forced by Definition 3.1 itself: `totalDegree_fC_eq` (over a field
   deg f_C = |C|) and `degree_hyps_necessary` (an edge forces q ≤ D; for q ≥ 2 every vertex
   degree is ≤ D).
7. **Where "sufficiently large b" enters Lemma 4.2.** (a) The paper takes D = L = ⌊b^{1/100}⌋,
   q ∈ {2,3}, maximum degree 3. Then `q ≤ D` and `deg ≤ D` need L ≥ 3, i.e. b ≥ 3^100. (b) "dim
   U ≥ dim V/2 for large b" is the good fraction 1 − o(1) ≥ 1/2 from Lemma 4.1. In Lean (b) is
   the hypothesis `hhalf` (derived in the T8 files from 361's premise theorems), and (a) is the
   pair of hypotheses `hqD`, `hdeg`. (c) n = b² ≥ 2 holds for b ≥ 4. Nothing else in the proof
   of Lemma 4.2 uses largeness. The n/20 in (4.2) is a hypothesis on s (Lemma 4.1's job).
8. **Property 1 in full strength.** Definition 3.1 quantifies over all words of length ≤ D,
   including repeated letters and conflicting values (T_{e,a}T_{e,b}, a ≠ b); these are handled by
   orthogonality and idempotence in the group algebra. `polyOp_order_indep` formalizes the
   remark that every order of factors gives the same value on U.
9. **Characteristic p.** `lemma42` works over any field with an element of order q (q ≠ 0 in K is
   then automatic). `lemma42_charP`: for a prime p ∤ q, the algebraic closure of F_p (a field of
   characteristic p) provides ω. The paper takes a finite extension of F_p; any field works.

## 4. What Proposition 3.2 would need (not formalized)

Proposition 3.2 (p.4): a CNF of width ≤ 3 with a local evaluation through degree D and
dim U ≥ dim V/2, refuted in depth d and size S, has D < 100(p+1)((p−1)⌈4 log(4S+4)⌉)^d.
A formalization needs:

1. **Section 2.2 proof system (p.3–4).** Formula trees with variable leaves, negation, set-valued
   disjunctions and multiset-valued MOD_{p,j} gates; singleton disjunctions identified with
   their child; ⊥ = ⋁∅. Lines and refutations; initial clauses; fresh variables; excluded
   middle; weakening (both forms), cut, merging/unmerging (the double arrow is two whole-line
   rules); the empty-test axioms; the recurrence (2.1) Y ↔ ((X ∧ ¬B) ∨ (Z ∧ B)) and the four
   clauses (2.2). Depth (negations free) and size (sum of tree node counts of written lines).
2. **Section 3.1, Lemma 3.3 (p.5).** The word set M (length ≤ a), the minimum-growth subspace
   W ≤ U (Petridis) minimizing r = dim MW / dim W, Z = MW, 1 ≤ r ≤ 2 (from U itself and
   dim U ≥ dim V/2), Boolean evaluation on Z through degree D − a, and the rank comparison
   rank(F|Z) ≤ r rank(F|W).
3. **Lemma 3.4 (p.5–6).** Rank reduction: for Boolean-valued g_i of degree ≤ a, some
   Q = Σ c_i g_i with c_i ∈ {0,1} satisfies R(P(1 − Q^{p−1})) ≤ (1 − 1/(2r)) R(P), with the
   greedy coefficient choice and the commuting-idempotent argument on Y = F_P W.
4. **Section 3.3 (p.6).** Parameters (3.2): t = ⌈4 log(4S+4)⌉, a = ((p−1)t)^d, D ≥ 100(p+1)a;
   the polynomials B_A over F_p (negation, MOD gates via (Σ − j)^{p−1}, disjunctions via t
   rounds of Lemma 3.4 as in (3.3)); the degree bound ((p−1)t)^j at depth j; the counting
   2S(3/4)^t < 1 to pick the common vector ξ ∈ W in all kernels; (3.4).
5. **Lemma 3.5 with Appendix A (p.7, p.13).** Induction over lines: (A.1), (A.2) for ≤ 3
   children (initial clauses: f_C vanishes on U, which is exactly what `LocalEval.kill`
   provides), weakening, cut, merging and unmerging, the modular axioms and (2.1)/(2.2), and
   the degree accounting (5a, 2a, 10a, 15a within (3.2)).
6. **Width.** Proposition 3.2 is stated for width ≤ 3. The Tseitin CNF has width
   max(q, max degree), so it applies to q ∈ {2,3} with maximum degree 3. For larger width,
   (A.2) for a constant number s of children costs about s + 2a, or use 350's Proposition 3.2'
   (`side-project350_workdir/NOTES.md` §2: D < max{100(p+1)a, a + D0 + 1}).
7. **Field.** F_p-polynomials evaluated at operators over K of characteristic p (the Fermat
   step Q − Q^p vanishing on the cube). `lemma42_charP` supplies such a K; the evaluation map
   from F_p-polynomials to K-operators would still have to be set up.

## 5. Files

- `lean/Lemma42.lean`: T1–T7 and the side results.
- `lean/TseitinLocalEval.lean`: verbatim 361 `TheoremBCor.lean` (lines 1–5056, checked with
  `diff`), marker `-- ===== END OF VERBATIM COPY OF 361 TheoremBCor.lean =====`, then the body of
  Lemma42.lean (sha256 recorded in the header), then `SP362B` (bridge and
  `tseitin_local_eval`).
- `lean/TseitinLocalEvalQ2.lean`: the same construction from 361 `TheoremACor.lean` (lines 1–1388),
  with `SP362B2` and `tseitin_local_eval_q2`. Over Z/2, 361's `cob2` (g_i + g_j) equals
  `SP362.cob` for every orientation (`cob2_eq`).
