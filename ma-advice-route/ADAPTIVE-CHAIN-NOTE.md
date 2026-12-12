# Adaptive SAT predictors with correction chains (working note)

Written 2026-12-12 10:10. Nothing was posted. Status words: **exact** = brute force here (`chains.py`,
under fate); **proved** = short argument given here (paper, not machine-checked); **paper** =
their argument re-derived; **unsure** = not settled. I read their Lean source (in the post and
`Adaptive.lean`) statement by statement but did not recompile it; the coordinator did.

## Verdicts

| item | verdict |
|---|---|
| the count comparison (a reported run is lexicographically below the true run in YES counts) | **paper**, correct; Lean `priority`, `toTop` say this |
| the chain certificate and the tag rule | **paper**, correct; Lean `pooled`, `pooledPrediction` say this |
| the triangular pattern and m ≤ rank | correct; Lean `triangle`, `rankBound`, `boundedTag` |
| `oracleBridge` supplies the two hypotheses | correct; `causal`, `valid`, `complete` are the right hypotheses |
| clocks and the overflow rule | **paper**, correct, with one fact to state (chains are prefix-closed) |
| the stress test: 2^d − 1 changes; a common singleton gives at most one | **exact** for d = 1, 2, 3 |
| their question: can witness reuse across queries bound the pattern? | **partly.** Reuse through any translation maps is sound and can only shorten chains (proved). It bounds the pattern by the number of underlying solutions when the queries share witnesses through such maps (proved; exact on a prefix-search example). It cannot beat the distinct-singleton example, where the bound equals the census of the query tree, so that example is excluded only by a hypothesis limiting the number of independent witnesses. Whether paired MA admits such a procedure: **unsure**, no progress |

## 1. Do the Lean statements say what the prose claims?

| Lean | what it states | matches the prose? |
|---|---|---|
| `priority` | r rounds, t queries each; if A's YES set is inside T's at every round reached with equal earlier answers, then A = T or the YES counts agree up to some round where A's is smaller | yes ("tied counts force the same answers") |
| `history` | with true answers T, witness words Z exist for T such that any valid (A, z) is count-smaller or equals T with z ≤ Z pointwise and the same output | yes; it is the "word at every query" convention, where a NO also carries a (failing) word |
| `changes` | abstract chains: (pass b ∧ ¬pass ¬b) ⟺ a chain of m changes exists, none of m + 1, and the top's readout is b | yes; no cross-checks at this level |
| `clean`, `pooled` | clean(x, y): no YES witness of x satisfies a NO query of y. pooled: clean(f i, f j) for all i ≤ j ≤ n, consecutive outputs differ, and some YES witness of f(i+1) satisfies a NO query of f(i) | yes: rule 2 includes i = j ("its own and all later runs"), rule 1 is the gain |
| `triangle` | from a pooled chain: queries q_i and witnesses w_i with V(q_i, w_i) and ¬V(q_i, w_j) for j < i | yes |
| `pooledPrediction` | given `real` (every x is clean against T) and `gain` (a different output yields a witness of T for a NO query of x): the tag m is exclusive for b iff m is the longest chain and out T = b | yes |
| `rankBound`, `boundedTag` | for any matrix over any field whose nonzero pattern is V: m ≤ rank; and some m ≤ rank is an exclusive tag for the true output | yes; W must be finite |
| `oracleBridge` | for histories with `causal` (same earlier answers as T ⇒ same queries), `valid` (every reported YES has a valid witness) and `complete` (T says YES to every satisfiable query on its path): `real` and `gain` hold, with no/yes read off the histories | yes |

Not in the Lean, and said so in the post: the machine, its clocks, and the examples. Three
things the prose uses that are not Lean statements, all immediate:
1. chains are prefix-closed, which gives "below the longest chain both sides accept, above
   neither" and the overflow rule;
2. T must itself be one of the histories (it is, being valid);
3. `out` depends only on the answers (it does in `oracleBridge`).

## 2. The prose arguments

- **Tag rule.** With m* the longest chain: for m < m* a chain of m + 1 changes exists (a prefix),
  so both sides accept; for m > m* neither; for m = m* every chain of m* changes ends at the
  true output, because otherwise the true run could be appended: its NO queries are really
  unsatisfiable, so every cross-check passes, and by the count comparison it supplies a
  witness for a query the previous run reported NO. So every tag abstains or reports the
  procedure's true output. This is the tagged property (Q′ style) **provided the procedure
  itself is right whenever it predicts**.
- **Overflow.** If m* ≥ 2^n every n-bit tag has m < m*, so all tags abstain. No wrong exclusive
  prediction can come from a long chain.
- **Clocks.** A chain of m ≤ 2^n runs, each with its queries and witnesses of size S, costs
  about m·S to guess and m²·S² satisfaction checks to cross-test: within 2^(O(n)) when S is.
- **Triangular pattern.** Also: the q_i are distinct satisfiable queries and the w_i distinct
  witnesses. So m* ≤ rank ≤ min(number of satisfiable queries reachable in reported runs,
  number of witnesses).

## 3. The stress test (exact)

Brute force over all chains for a depth-d tree with one query per round, out = last answer:
- distinct singleton per node: m* = 1, 3, 7 for d = 1, 2, 3, i.e. 2^d − 1;
- one common singleton query: m* = 1;
- in every case all longest chains end at the true output.
The order argument in the post is right: in increasing binary order a node answered YES is
never answered NO later, so the cross-checks pass.

## 4. Their question: reusing witnesses across queries

**Reuse is always sound** (proved). Let τ be any family of maps turning a witness into
candidate witnesses for other queries. Replace the cross-check "w does not satisfy q" by "no
translate of w satisfies q", i.e. replace V by its closure V^τ(q, w) = ∃ translate w′ of w with
V(q, w′). The two facts the tag rule needs survive: the true run's NO queries are
unsatisfiable, so nothing satisfies them, translated or not (`real`); and the gain step is
unchanged. So `pooledPrediction` applies with V^τ in the cross-checks, chains for V^τ are
chains for V, and m* can only decrease. The maps need not be correct, only computable within
the budget.

**What it buys** (proved). The pattern is now triangular for V^τ. If the queries share
witnesses through a base relation, that is, there are maps β from witnesses to "base
solutions" and a relation C with V^τ(q, w) ⟺ C(q, β(w)), then the w_i have distinct base
solutions and **m* ≤ the number of base solutions that occur**. This is the rank bound for C.
When the witnesses are literally the base solutions (same alphabet), the plain rank bound
already gives it and no maps are needed; maps matter when the same solution is encoded
differently for different queries.
*Example (exact).* Prefix search for a satisfying assignment: the query at a node with answers
p is "some solution has prefix p·1", witnesses are solutions. Then clean(x, y) says every
witness of x is lexicographically at most y's answer string, the answer strings increase
along a chain, and each change uses a new solution between consecutive strings. So
m* ≤ number of solutions. Brute force, 200 random solution sets at depth 2 and 3 with two
output rules: m* ≤ |Sol| and ≤ the number of satisfiable queries, always; the largest seen was
5 with 6 solutions. So self-reducibility alone does not make chains short; **few solutions**
do (a unique solution gives m* ≤ 1).

**The distinct-singleton example.** There the 2^d − 1 queries have unrelated solutions, no map
relates them, and the bound "number of base solutions" is 2^d − 1, which is attained. So a
reuse-based test does not survive it in the sense of beating it; the example is excluded
exactly by a hypothesis of the form "the YES answers of all reported runs are explained by
fewer than 2^n underlying solutions". Note that 2^d − 1 is also the census of the query tree
(the number of satisfiable queries in it), and m* ≤ that census in general. So on independent
queries the chain certificate costs the same tag length as the count tag of project 116
applied to the whole tree, and it improves on it exactly when the witnesses are shared. For
trees too large to take a census of, it is the only one of the two that can apply.

**Other forms of reuse asked about** (my reading):
- *Downward self-reducibility:* this is the prefix-search case; bound = number of solutions
  of the root instance.
- *Random self-reducibility, witness-mapping reductions to one complete problem:* they give
  the maps τ, hence soundness, but the base solutions are those of the reduced instances, and
  nothing bounds their number unless the instances reached are few or have few solutions.
- *Isolation (unique solutions):* would give m* ≤ (number of distinct base instances), but a
  deterministic procedure cannot isolate; with the usual randomized isolation the queries are
  no longer fixed.
So the useful hypothesis is about the **number of independent underlying witnesses on the
reported runs**, not about how witnesses are moved between queries.

**Unsure.** Whether any adaptive procedure for arbitrary paired MA has such a small witness
base on infinitely many lengths. The post says it has none; neither do I. By projects 115 and
116 a positive answer for all paired MA languages would give NEXP ⊄ P/poly.

## 5. Script

`chains.py`: exhaustive longest-chain search under the post's rules (the Lean `pooled`), for
the two stress-test trees at depth 1 to 3 and for prefix search on 200 random solution sets;
also checks that every longest chain ends at the true output.

## Files

`DONE.md`, `PROGRESS.md`, `chains.py`, and the given files.
