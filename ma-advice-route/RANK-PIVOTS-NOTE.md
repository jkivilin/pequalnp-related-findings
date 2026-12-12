# A rank criterion with only true SAT paths (working note)

Written 2026-12-12 15:27. Nothing was posted. Status words: **proved** = short argument re-derived or given
here (paper, not machine-checked); **exact** = computed here over F₂ on toy instances
(`rank.py`, under fate); "mine" marks my own remarks; **unsure** = not settled.
NEXP ⊆ P/poly appears only as the hypothesis of the statement being checked; no hardness
hypothesis is used as a premise.

## The directions

Fix the tag budget and the verifier; this fixes c. Call a solver with its matrix *working at
n* if it finds an accepted input of every circuit of size and width ≤ n^c and density ≥ 2/3.
- **Forward:** NEXP ⊆ P/poly ⟹ there is c such that for every solver and matrix, at every large
  n where it works, a T-tuple with the pivot property exists.
- **Converse:** NEXP ⊄ P/poly ⟹ some solver and matrix work, for every c, at infinitely many n
  with no such T-tuple.
- These are contrapositives of each other up to the order of the quantifiers over c and
  the solver, and both orders hold: the forward statement has "∃c ∀solver", the converse
  "∃solver ∀c", so separation ⟺ "∃ solver, matrix: ∀c, infinitely often it works and has no
  T-tuple". The stated equivalence is exact. As before it is a reformulation.

## Verdicts

| item | verdict |
|---|---|
| (a) the argument | **correct** (proved; the linear-algebra steps exact on toy instances) |
| (b) the converse and the equivalence | **correct** (proved) |
| (c) fully sequential SAT access | **not with this method** (mine): the tag has to pin the true run, and here it does so with one number per round of adaptivity. The argument extends to any polynomial number of batches, not to 2^s rounds. I found no shorter object that pins a sequential run: **unsure** whether one exists |

## 1. (a) The argument

- **Tags.** t ≤ 2^n and s numbers below t·2^s: s(s + n) + n = O(n⁴) bits, within n⁶. Verification
  simulates t ≤ 2^n runs of 2^s steps, evaluates matrix entries in 2^(O(s)) and eliminates
  matrices of that size: 2^(O(n²)), below the cutoff. ✓
- **Exactness at V_t** (proved; script K4). Induction over batches. If the reports before batch
  b are right, the batch-b queries are the true ones. The tuple's true ranks then equal
  the tag in the earlier coordinates (certified from below, and the tag is the
  lexicographic maximum), so its true rank through b is at most the b-th coordinate; the
  minor certifies at least that. A nonsingular minor of size equal to the rank of a set
  of rows restricts the row span injectively to its columns, so a row in the span is
  nonzero iff it is nonzero on one of those columns (script K1: 37,926 span vectors). So
  the reports of batch b are right. Hence every certificate at the tag V_t is a
  maximising tuple with its true run. ✓ Script K4: on 60 toy instances all 226 certified
  pairs are maximising with exact runs.
- **Soundness.** The candidate test adds a message whose circuit gets no solution from the
  pooled simulation; it implies the other test. A perfect YES message has an empty
  rejection circuit and passes for every tag, false tags included. ✓
- **Forcing.** At the tag (t, V_t) the weaker test holds on NO (a maximising tuple supplies
  minors). If the stronger failed for infinitely many n at some t < T, the pair would
  predict soundly infinitely often. So eventually, for every t < T, there is a dense D
  whose pooled simulation gives no solution. ✓
- **Lexicographic increase** (proved; script K2). The solver works, so D's true run differs
  from the pooled one. A pooled "yes" is always true; so at the first difference a true
  query of D, at some batch b, is satisfiable but zero on all pooled columns. If it were
  in the span of the tuple's rows through b it would be nonzero on a column of the
  batch-b minor. So the rank through b rises, and the earlier coordinates do not fall:
  V_(t+1) > V_t. ✓ Script K2: 45 such cases, all with a greater vector.
- **Deletion.** Deleting a member of a maximising T-tuple gives a vector that is ≤ V_T in each
  coordinate and ≤ V_(T−1) < V_T lexicographically, so some coordinate drops. (A repeated
  member could be deleted without any change, so the T members are distinct.) ✓
- **Pigeonhole and independence** (proved; script K3). At least T/s members share a batch b.
  Each has a row through b outside the span of all other members' rows through b. If a
  nonempty sum of such pivots lay in the span of the rows of the members outside the
  group, one pivot would lie in the span of the others' rows. ✓ Script K3: 161 groups.
**Correct.**

## 2. (b) The converse

Under separation the solver asks, in one batch, for the universal NE slices through
width √n (as satisfiability instances of size 2^(O(√n)) ≤ 2^s) and runs the generator of
20340629; for each c it works at infinitely many n. Its queries do not depend on D, so for
any tuple of T ≥ 2 circuits deleting a member removes no row, and no rank drops: there is
no T-tuple. ✓ Together with section "directions" the equivalence is exact.

## 3. (c) Sequential access (mine)

- **What the batches are used for.** The only place is the tag: one cumulative rank per
  round of adaptivity, which makes the existential certificate exact round by round.
  The number of rounds enters nowhere else.
- **What extends** (proved). Any number B of batches with B·(s + n) within the tag budget; and
  since the budget may be any fixed polynomial (the verifier and c then depend on it),
  any polynomial number of adaptive rounds, each of unbounded width.
- **Why 2^s rounds do not.** Treating step j of all members as batch j gives a rank vector
  with 2^s coordinates. It is nondecreasing, but it can jump at every step, already for a
  single circuit whose run asks 2^s independent satisfiable queries; so listing its jumps
  is no shorter. Counting satisfiable queries, or the final rank alone, does not pin the
  run: a false "no" leads to a different path with its own queries, which is the fake
  path the criterion is meant to exclude.
- **What would be needed.** A tag of polynomial length from which an existential test can
  certify the true run of a deterministic machine with 2^s adaptive SAT queries, on a
  tuple of up to 2^n inputs. The standard object is the lexicographically greatest
  witnessed answer sequence, which has 2^s bits. A succinct circuit for it would do, but
  its size is an unspecified polynomial that depends on the budget, the circularity
  already met in note 131. I have no proof that a short pinning tag is impossible.

## Script

`rank.py`: K1 minors; K2 lexicographic increase; K3 deletion and independence; K4 exactness
at the tag V_t.
