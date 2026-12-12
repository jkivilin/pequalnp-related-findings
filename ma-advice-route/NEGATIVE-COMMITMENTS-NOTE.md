# Reserve-then-delete storage and negative commitments (working note)

Written 2026-12-12 13:28. Nothing was posted. Status words: **proved** = short argument given here (paper,
not machine-checked); **exact** = integer arithmetic computed here (`reserve.py`, under
fate); **paper** = their argument re-derived; **unsure** = not settled.

## Verdicts

| item | verdict |
|---|---|
| (a) claim 1: every rule "yes iff some consistent accepting branch keeps the positives legal", for a hereditary family with ≥ U − B free columns per row, is defeated on all rows in every completion | **correct** (paper; arithmetic exact) |
| the shifts are recovered within the budgets; (1 + o(1))·r/s positive probes | correct |
| (b) claim 2: against W with λ = 2 and h = ⌊(r − 10a)/s⌋, success needs more than h = (1 − o(1))·r/s positive probes | **correct** (arithmetic exact). One step to state: (2^s + 1)^(h+1) = 2^((h+1)s + o(1)), not 2^((h+1)(s+1)); with the cruder bound the claim would fail |
| (c) can negative commitments block reserve-then-delete? | **yes, cheaply** (proved): answer "no" to every group test and commit that the helper row stays without positives. One row is given up, and all those "no" answers are permanently true. The two-step variant (write the helper first, then tie the targets) costs one committed zero per target |
| what a successful rule must look like | it must answer "no" to some queries that have a legal accepting branch, and protect each such "no" by a commitment that restricts future positives (proved from claim 1). Whether a complete rule of this kind keeps a dense completion against every preprocessor below 3n³ is **unsure**; section 3 states the remaining condition precisely |

## 1. (a) Claim 1

- **A good branch exists** (paper). With independent uniform shifts: some logical slot has no
  copy in the helper's free columns with probability ≤ N·(B/U)^n; a copy touches an earlier
  commitment with probability ≤ nNH/U; two copies collide with probability ≤ (nN)²/U. The
  exponents are −13,064, about −1.7·10⁷ and −1.7·10⁷ at n = 16 (script R1). So good shifts
  exist.
- **Reserve.** One free copy per logical slot: N cells in the helper's free set, jointly legal
  by the hypothesis. With the reserve in place each target row still has ≥ U − B free
  columns, so a positive (i, x_i) can be added for each target in turn, avoiding committed
  zeros. Everything fits in one test: nN + g ≤ T (2^3325 against 2^4096 at n = 16).
- **Delete.** The set "earlier positives + the digits of the chosen x_i + the cells (i, x_i)" is a
  subset of a legal set, hence legal. Together with zeros on all other physical cells it is
  a consistent accepting branch: exactly one positive per bin, positives at the decoded
  columns. So the rule must answer yes. **The order is the point:** the x_i are chosen after
  every digit has been reserved, so whatever x_i the hypothesis offers can be encoded.
- **Every completion, any tie choice.** Whatever accepting branch is frozen has this shape:
  some shifts, one positive per bin, and positives at the columns those digits spell.
- **Shifts.** After the first yes there is a frozen witness. For a longer prefix: yes freezes
  a full witness with it; no means the existing frozen witness does not have it (it would
  itself be a legal accepting branch with no new positives), so it has the other bit. n·r
  questions per group; (M/g)(nr + 1) = 2^7196 ≤ Q = 2^8192 at n = 16; committed cells 2^10521 ≤
  H = 2^12288; record bits within b.
- **Solver.** Reads its group's shifts, probes its n·t·2^d ≤ 2^s cells without adaptivity,
  finds one positive per bin (the witness with exactly these shifts is frozen, zeros
  included), outputs the decoded column. t = ⌈r/d⌉ positive probes: 1.103·r/s at n = 16,
  1.030 at 32, 1.009 at 64.
**Correct.** It contains the scheme of note 146 and needs nothing about lists.

## 2. (b) Claim 2

λ = 2, M = 2^⌈5a/2⌉ > b + 1. With h = ⌊(r − 10a)/s⌋: log₂ K ≤ ⌈5a/2⌉ + s + 1 + (h + 1)s + 1 ≤ r − 7a
(script R2: 16,747,010 against 16,748,544 at n = 16), and H + K + 4HK ≤ B. So by note 146 some
dense row can be hidden from every run meeting at most h positives: h = 0.9976·r/s at
n = 16, 0.99996 at n = 64. With claim 1 the constant 1 is sharp for this class. **Correct.**
The bound on K uses (2^s + 1)^(h+1) ≤ 2^((h+1)s + 1); writing 2^((h+1)(s+1)) instead adds about n⁴ to
the exponent, which is more than 7a.

## 3. (c) Negative commitments

**Why claim 1 leaves no room inside its class** (proved). The class is: legality depends on
the positives only, is hereditary, leaves ≥ U − B free columns per row, and the rule says
yes whenever a legal accepting branch exists. Claim 1 defeats all of it. So a rule that
survives must say "no" to some query that has a legal accepting branch. That "no" is then
not protected by heredity: it has to be protected by something that restricts what can
become positive later.

**The trick itself is blocked for almost nothing** (proved).
- Rule: answer "no" to every group test and commit "the helper row receives no positive".
- Every accepting branch of a group test needs one positive per bin in the helper, and
  those are new positives (the helper is empty). With the helper permanently empty no
  branch can ever accept, whatever the shifts. All these "no" answers are true forever.
- Cost: one row given up as a candidate for the dense row. Nothing else is committed.
- If the preprocessor uses a different helper per group, the cost is one row per group,
  2^(7a/4) rows at most, far below M.
- A helper need not even be given up if the adversary instead promises never to place a
  digit pattern in it and, should that row become the dense one, to keep the decoded
  target columns zero; I did not need this refinement.

**A two-step variant, and why zeros are the right currency** (proved).
- Step 1: a test involving the helper only ("for some shifts there is one positive per bin").
  All its new positives are in one row.
- Step 2, per target: "(i, x) is positive, where x is the column spelled by the helper". The
  helper cells are already committed, so the only new positive is in row i.
- A rule that accepts branches whose new positives lie in one row accepts both steps and
  has built the storage. So "one row at a time" is not a sufficient restriction.
- With negative commitments step 2 costs one zero: answer "no" and commit (i, x) = 0. Row i
  loses one column and remains a candidate. Over all targets: one zero per row.
- In general a refused branch can be killed by a zero at any of its still-uncommitted
  positive probes, and zeros in rows that end up sparse are free.

**What remains to be shown for a complete rule** (unsure). State of the adversary: committed
positives S, committed zeros N, rows given up, and the list of refused queries. A "no" to q
is permanent iff every branch of q keeps a zero among its positive probes forever.
- Branches needing a new positive in a row that is given up, or at a committed zero, are
  dead. The others are alive and must be killed when they become dangerous.
- A live branch becomes dangerous when all its missing positives lie in one candidate row:
  then that row could not be made dense unless one of those columns is excluded.
- So at the end, for the chosen row i, the family of residual sets (pos(branch) ∩ row i over
  live branches of refused queries whose other positives are committed) needs a hitting set
  of zeros within B, together with the solver's list. And during the game every forced
  yes must choose its positives so that this stays possible for enough rows.
- Forced queries are those that a dense row satisfies by itself; the adversary may satisfy
  them in a row of its choice with columns of its choice. The open point is to show that
  this freedom always suffices, with a bound on rows given up of about one per query
  (2^(2a) in total, below M = 2^(5a/2)), rather than one per probe (2^(3a)).
- I have no counterexample: every multi-row pattern I tried (the group test, the two-step
  variant, a choice among many disjoint blocks) is refused at the cost of at most one row
  or a few zeros per query. I also have no proof.

## Script

`reserve.py`: R1 claim 1's budgets and probabilities; R2 claim 2; R3 the counts for the
refusals of section 3.
