# A lazy adversary against sparse decoys (working note)

Written 2026-12-12 13:01. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = computed here (`lazy.py`, under fate; the adversary
simulated with rational arithmetic on small instances); **paper** = their argument
re-derived; **unsure** = not settled.

## Verdicts

| item | verdict |
|---|---|
| (a) the potential argument | **correct** (proved; exact on 900 adaptive runs) |
| "old no answers survive" (the projection) | correct: the quantifiers work because legality is hereditary by definition and the final positive set is legal on every subset that a path can use |
| existence of a missed row | correct: the actual record's own term gives (hit rows) ≤ (b + 1)/log₂ λ < M |
| loads and the count of exclusions | correct: fewer than 2HλK heavy columns, at most H + K + 2HλK zeros |
| "a record can gain just one hit row" | correct, because all fresh positives lie in one row |
| the parameters at a = n³ | correct, with a remark: **λ = 2^(r/2) is far larger than needed**. λ = 2 with M ≥ b + 2 rows works and allows lists of length up to B/(8H), i.e. advised row-local solvers with up to about r − 6s − 3a feedback bits, instead of none |
| so this answers the "unsure" of note 141 | **yes for row-local solvers**: with a single hidden dense row the threshold is 2n³ + O(1) rows-exponent, matching the trivial converse (prefix search row by row) |
| (b) cross-row probes | **partly** (proved; exact on 300 runs): handled when the positions of a solver's cross-row probes depend on at most g ≤ r − 6s − 2a − O(1) bits of the record. The general case is open; the obstacle is stated below |

## 1. (a) The argument, with the quantifiers

Notation: S committed positives, N committed zeros, P the final positives, F the fresh
positives of the chosen row i, h_z(A) the number of rows whose list L(z, ·) meets A.

1. **Invariants.** S is legal and |S| ≤ H (a yes freezes at most T cells). W(∅) = 2^b.
2. **A missed row.** Legality with A = S gives W(S) ≤ 2^(b+1); the term of the actual record z* is
   λ^(h_(z*)(S)) ≤ 2^(b+1), so fewer than M rows are hit, as M·log₂ λ > b + 1.
3. **The dense row.** Σ_x load(x) = Σ_z |L(z, i)|·λ^(h_z(S)) ≤ K·W(S) ≤ K·2^(b+1), so fewer than 2HλK
   columns have load above 2^b/(Hλ). Zeros of row i: committed zeros (≤ H), the list (≤ K),
   heavy columns. Other rows keep ≤ H ones.
4. **Yes answers** stay true: their paths' positives are in S ⊆ P, their zeros are committed
   zeros, which row i excludes and other rows never turn on.
5. **No answers.** Suppose a path π of a query answered "no" at time τ accepts in the final
   oracle. Its positives lie in P and its zeros outside P.
   - π was consistent with the commitments at time τ: S_τ ⊆ P and N_τ is disjoint from P.
   - So "no" was given because S_τ ∪ pos(π) was not legal. But S_τ ∪ pos(π) ⊆ P, and legality
     is a condition on all subsets, hence hereditary. So it is enough that every subset
     A ∪ F′ of P, A ⊆ S, F′ ⊆ F, satisfies the inequality.
   - W(A ∪ F′) − W(A): a record z changes only if row i becomes hit, so the increase is at
     most (λ − 1)·λ^(h_z(A)) ≤ (λ − 1)·λ^(h_z(S)) for the records with a listed column in F′
     (monotonicity of h in A is used here), in total ≤ (λ − 1)·Σ_(x∈F′) load(x) ≤ 2^b·|F′|/H.
     With W(A) ≤ 2^b(1 + |A|/H) this is the inequality for A ∪ F′.
   So P is legal, and the path would have been accepted at time τ. Contradiction. **Correct.**
   The check at time τ was against fewer commitments, but that is the right direction:
   what matters is that the set tested then is a subset of the final legal set.
6. The list of row i contains no positive: it is excluded, and row i was not hit in S.

**Simulation** (exact, `lazy.py`). Random adaptive preprocessors (each query a list of up to
five paths of ≤ T probes, chosen from the previous answers), random lists with popular
columns to create collisions, three parameter sets satisfying the hypotheses (M = 5, 3, 6;
U = 256, 512; λ = 2, 4), 900 runs. In every run: a missed row exists; row i has ≤ B zeros and
the others ≤ H ones; every yes has its frozen path accepting in the final oracle; **no path
of any query answered "no" accepts in the final oracle** (257 no answers in total, all paths
enumerated); the list misses; and the legality inequality holds on sampled sets A ∪ F′.

## 2. Parameters

- At a = n³ they take λ = 2^(r/2), M = 2^(2a), K ≤ 2^(2s+O(1)) (programs × steps, no feedback bits).
  Then 2HλK = 2^(3a + r/2 + 2s + O(1)) ≤ B = 2^(r−4s). Correct.
- **Smaller λ is better.** The only use of λ is M·log₂ λ > b + 1. With M ≥ b + 2 rows (still
  M = 2^(2a+O(1))) take λ = 2. Then the condition is H + K + 4HK ≤ B, so lists of length up to
  B/(8H) = 2^(r−4s−3a−O(1)) are allowed: all zero-answer probes of advised row-local solvers
  with up to r − 6s − 3a − O(1) feedback bits. With λ = 2^(r/2) only about r/2 − 3a − 6s feedback
  bits fit.
- So for row-local solvers and one hidden dense row among M = 2^(2a+O(1)): no bits-only
  preprocessor of record length b helps. The trivial converse (prefix search, r bits per
  row) needs b ≥ M·r. The two meet up to the factor r: the exponent is 2n³ + O(log n). This
  settles the φ → 0 end of the "unsure" in note 141 for row-local solvers; note 141's
  converse 3n³ − log₂(1/φ) is not contradicted (at φ = 1/M it gives 1.5·n³, weaker than the
  prefix search).

## 3. (b) Cross-row probes

**What goes wrong** (my reading). A solver for row i that also probes other rows has a list
that depends on what it finds there, i.e. on S, not only on the record. Two things break:
- the lists in W are no longer fixed in advance, and h_z is no longer monotone in the set;
- if hits are defined through all probed cells, one committed cell can be probed by the
  solvers of many target rows under one record, so a record can gain many hit rows at once
  and the increment is λ^(many), not λ.
The second point is not an artefact: a frozen path may contain a positive in row i together
with positives elsewhere that encode where it is ("pointers"). A row-local solver cannot
use them; a cross-row solver can. The adversary can avoid this (answer no; such a query is
false in the final oracle unless it commits the pointers), but the potential as defined
does not tell it to.

**A case that works** (proved; exact on 300 runs). Suppose for each target row i the set of
cells that its solvers cross-probe when all answers are zero depends on at most g bits of
the record. Let C be the union over rows and over the 2^g values; |C| ≤ M·2^(g+2s).
- Add to the rule: a path may not create a positive in C. Add to the exclusions of row i
  the cells of C in that row.
- Then P is disjoint from C, so a later accepting path has no positive in C and the
  projection argument of section 1 goes through unchanged.
- All cross-row probes of row i's solvers land in C, see zeros, and the solver behaves like
  a row-local one with the list L(z, i).
- Cost: |C ∩ row i| ≤ M·2^(g+2s) more zeros, within B when g ≤ r − 6s − 2a − O(1).
Natural solvers (read a slot of the record addressed by the row, then probe) are of this
kind whenever the slot has at most g bits; g is almost r.

**The general case** (unsure). If the positions of cross-row probes depend on unboundedly
many record bits, C cannot be enumerated. One would want W to charge a record for every
target row whose cross-row probes meet a positive, and to keep fresh positives of row i
from being charged for other rows' probes into row i. I did not find a potential with a
one-row increment for that. I also did not find a preprocessor and cross-row solver that
beat the adversary below 3n³, so I cannot say which way it goes.

## Script

`lazy.py`: the adversary, the final oracle, and all checks listed in section 1; a variant
with a forbidden cell set for section 3.
